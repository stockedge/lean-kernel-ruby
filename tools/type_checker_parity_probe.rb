# frozen_string_literal: true

require "tmpdir"
require "open3"
require "json"
require_relative "../lib/prelude"

module TypeCheckerParityProbe
  module_function

  def official_results(dir)
    File.write(File.join(dir, "Check.lean"), <<~LEAN)
      import Lean
      open Lean

      private def addAxiom (env : Environment) (name : Name) (type : Expr) : Environment × Bool :=
        match env.addDeclCore 0 0 (.axiomDecl {
          name := name, levelParams := [], type := type, isUnsafe := false
        }) none with
        | .ok next => (next, true)
        | .error _ => (env, false)

      private def addDefinition (env : Environment) (name : Name) (type value : Expr) : Bool :=
        match env.addDeclCore 0 0 (.defnDecl {
          name := name, levelParams := [], type := type, value := value,
          hints := .opaque, safety := .safe
        }) none with
        | .ok _ => true
        | .error _ => false

      unsafe def main : IO Unit := do
        initSearchPath (← findSysroot)
        let env ← importModules #[{ module := `Lean }] {}
        let nat := mkConst ``Nat
        let trueIntro := mkConst ``True.intro
        let fType := mkForall `x .default nat nat
        let (env, fAccepted) := addAxiom env `ParityProbe.f fType
        let badApp := mkApp (mkConst `ParityProbe.f) trueIntro
        let badAppAccepted := addDefinition env `ParityProbe.badApp nat badApp

        let orphanSort := mkSort (.param `unlisted)
        let orphanAccepted := (addAxiom env `ParityProbe.orphan orphanSort).2

        let dep := mkConst `ParityProbe.Dep
        let depType := mkForall `x .default nat (mkSort .zero)
        let eqNat := mkConst ``Eq [Level.succ .zero]
        let eqXX := mkApp3 eqNat nat (mkBVar 1) (mkBVar 1)
        let depCtorType := mkForall `x .default nat
          (mkForall `n .default nat (mkForall `proof .default eqXX (mkApp dep (mkBVar 2))))
        let depFamily : InductiveType := {
          name := `ParityProbe.Dep, type := depType,
          ctors := [{ name := `ParityProbe.dep, type := depCtorType }]
        }
        let depResult := env.addDeclCore 0 0 (.inductDecl [] 1 [depFamily] false) none
        let (env, depAccepted) := match depResult with
          | .ok next => (next, true)
          | .error _ => (env, false)
        let depValueType := mkForall `x .default nat (mkApp dep (mkBVar 0))
        let (env, depValueAccepted) := addAxiom env `ParityProbe.depValue depValueType
        let dataProjection := mkLambda `x .default nat
          (mkProj `ParityProbe.Dep 0 (mkApp (mkConst `ParityProbe.depValue) (mkBVar 0)))
        let dataProjectionType := mkForall `x .default nat nat
        let dataProjectionAccepted := addDefinition env `ParityProbe.dataProjection dataProjectionType dataProjection
        let proofProjection := mkLambda `x .default nat
          (mkProj `ParityProbe.Dep 1 (mkApp (mkConst `ParityProbe.depValue) (mkBVar 0)))
        let eqXx := mkApp3 eqNat nat (mkBVar 0) (mkBVar 0)
        let proofProjectionType := mkForall `x .default nat eqXx
        let proofProjectionAccepted := addDefinition env `ParityProbe.proofProjection proofProjectionType proofProjection

        IO.println (toJson #[fAccepted, badAppAccepted, orphanAccepted, depAccepted, depValueAccepted,
          dataProjectionAccepted, proofProjectionAccepted]).compress
    LEAN
    output, status = Open3.capture2e("lean", "--run", "Check.lean", chdir: dir)
    raise MiniLean::Error, output unless status.success?
    JSON.parse(output.lines.last)
  end

  def compare
    native = Dir.mktmpdir { |dir| official_results(dir) }
    checker = MiniLean::Prelude.new
    nat = checker.const("Nat")
    checker.declare("ParityProbe.f", checker.pi(nat, nat))
    bad_app = checker.app(checker.const("ParityProbe.f"), checker.const("True.intro"))
    bad_app_accepted = accepts? { checker.declare("ParityProbe.badApp", nat, bad_app) }
    orphan_accepted = accepts? { checker.declare("ParityProbe.orphan", checker.sort(:unlisted)) }

    dep = checker.const("ParityProbe.Dep")
    eq = checker.const("Eq", 1)
    dep_ctor = checker.pi(nat,
      checker.pi(nat, checker.pi(checker.app(checker.app(checker.app(eq, nat), checker.var(1)), checker.var(1)),
                                checker.app(dep, checker.var(2)))))
    dep_accepted = accepts? do
      checker.inductive({ "ParityProbe.Dep" => [checker.pi(nat, checker.sort(0)),
        { "ParityProbe.dep" => dep_ctor }] }, parameters: 1)
    end
    dep_value_type = checker.pi(nat, checker.app(dep, checker.var(0)))
    dep_value_accepted = accepts? { checker.declare("ParityProbe.depValue", dep_value_type) }

    local_subject = checker.app(checker.const("ParityProbe.depValue"), checker.var(0))
    data_type = checker.pi(nat, nat)
    data_value = checker.lambda_of(nat) { checker.proj("ParityProbe.Dep", 0, local_subject) }
    data_projection_accepted = accepts? do
      checker.declare("ParityProbe.dataProjection", data_type, data_value)
    end
    proof_type = checker.pi(nat,
      checker.app(checker.app(checker.app(eq, nat), checker.var(0)), checker.var(0)))
    proof_value = checker.lambda_of(nat) { checker.proj("ParityProbe.Dep", 1, local_subject) }
    proof_projection_accepted = accepts? do
      checker.declare("ParityProbe.proofProjection", proof_type, proof_value)
    end

    ruby_checked = [true, bad_app_accepted, orphan_accepted, dep_accepted, dep_value_accepted,
                    data_projection_accepted, proof_projection_accepted]
    raise "official/Ruby check mismatch: Lean #{native.inspect}, Ruby #{ruby_checked.inspect}" unless native == ruby_checked

    ruby_infer_only = [checker.kernel_infer_type(bad_app) == nat,
                       checker.kernel_infer_type(checker.sort(:unlisted)) == checker.sort([:succ, :unlisted])]
    raise "unexpected Ruby infer-only results: #{ruby_infer_only.inspect}" unless ruby_infer_only == [true, true]
    puts "Type checker parity: infer-only app/sort, checked app, Prop projection passed"
  end

  def accepts?
    yield
    true
  rescue MiniLean::Error
    false
  end
end

TypeCheckerParityProbe.compare if $PROGRAM_NAME == __FILE__
