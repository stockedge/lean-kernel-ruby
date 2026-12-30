# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/inductive_payload_parity_probe"

class InductivePayloadParityTest < Minitest::Test
  def test_inductive_exception_kinds_and_payloads
    expected = {
      "badFamilyResult" => ["typeExpected", {
        "ctx" => [], "ctxTypes" => [], "expr" => "raw0", "envNat" => true, "envFamilyAbsent" => true
      }],
      "badFamilyResultIndex" => ["typeExpected", {
        "ctx" => ["i"], "ctxTypes" => ["Nat"], "expr" => "Nat.zero", "envNat" => true,
        "envFamilyAbsent" => true
      }],
      "dependentParameterIndex" => ["typeExpected", {
        "ctx" => ["α", "i"], "ctxTypes" => ["Sort1", "first"], "expr" => "Nat.zero", "envNat" => true,
        "envFamilyAbsent" => true
      }],
      "dependentParameterChain" => ["typeExpected", {
        "ctx" => ["n", "j", "i"], "ctxTypes" => ["Nat", "FinFirst", "FinFirst"],
        "expr" => "Nat.zero", "envNat" => true, "envFamilyAbsent" => true
      }],
      "localResult" => ["typeExpected", {
        "ctx" => ["i"], "ctxTypes" => ["Nat"], "expr" => "last", "envNat" => true,
        "envFamilyAbsent" => true
      }],
      "badCtorResult" => ["other", "invalid return type for 'PayloadBadCtor.mk'"],
      "negativeOccurrence" => ["other", "arg #1 of 'PayloadNeg.mk' has a non positive occurrence of the datatypes being declared"],
      "badUniformParameter" => ["other", "invalid occurrence of datatype 'PayloadParam' being declared: it must be applied to the parameters and universe levels of the mutual declaration"],
      "parameterMismatch" => ["other", "parameters of all inductive datatypes must match"],
      "tooManyParameters" => ["other", "invalid inductive datatype declaration, incorrect number of parameters"]
    }

    assert_equal expected, InductivePayloadParityProbe.rows
  end
end
