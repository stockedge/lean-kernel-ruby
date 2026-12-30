import Lean

open Lean

initialize registerRubyKernelTraceClasses : Unit ← do
  registerTraceClass `rubyKernelProbe
  registerTraceClass `rubyKernelProbe.child (inherited := true)
  registerTraceClass `rubyKernelProbe.deep (inherited := true)
  registerTraceClass `rubyKernelProbe.deep.leaf (inherited := true)
  registerTraceClass `trace.x

private def report (label : String) (cls : Name) (opts : Options) : CoreM Unit := do
  let inherited : Std.HashSet Name := (({} : Std.HashSet Name)
    |>.insert (`trace ++ `rubyKernelProbe.child)
    |>.insert (`trace ++ `rubyKernelProbe.deep)
    |>.insert (`trace ++ `rubyKernelProbe.deep.leaf))
  let enabled := checkTraceOption inherited opts cls
  IO.println s!"TRACEPARITY {label} {enabled}"

#eval show CoreM Unit from do
  let empty : Options := {}
  let parentOn := empty.setBool `trace.rubyKernelProbe true
  let parentOff := empty.setBool `trace.rubyKernelProbe false
  let childOff := parentOn.setBool `trace.rubyKernelProbe.child false
  let childOn := empty.setBool `trace.rubyKernelProbe.child true
  let childWrongKind := parentOn.set `trace.rubyKernelProbe.child "not a Bool"
  let rootWrongKind := empty.set `trace.rubyKernelProbe "not a Bool"
  let deepOff := parentOn.setBool `trace.rubyKernelProbe.deep false
  report "default" `rubyKernelProbe empty
  report "root-on" `rubyKernelProbe parentOn
  report "root-off" `rubyKernelProbe parentOff
  report "child-inherited" `rubyKernelProbe.child parentOn
  report "child-overridden-off" `rubyKernelProbe.child childOff
  report "child-direct-on" `rubyKernelProbe.child childOn
  report "child-wrong-kind-inherits" `rubyKernelProbe.child childWrongKind
  report "root-wrong-kind" `rubyKernelProbe rootWrongKind
  report "unregistered-child" `rubyKernelProbe.other parentOn
  report "deep-inherited" `rubyKernelProbe.deep.leaf parentOn
  report "deep-parent-off" `rubyKernelProbe.deep.leaf deepOff
  report "trace-unrelated" `rubyKernelProbe (empty.setBool `trace.other true)
  report "literal-trace-name" `trace.x (empty.setBool `trace.trace.x true)
  report "unregistered-option-on" `rubyKernelProbe.unregistered
    (empty.setBool `trace.rubyKernelProbe.unregistered true)
  report "unregistered-option-off" `rubyKernelProbe.unregistered
    (empty.setBool `trace.rubyKernelProbe.unregistered false)
  let before ← getOptions
  let beforeEnabled ← isTracingEnabledFor `rubyKernelProbe
  IO.println s!"TRACEPARITY before-exception {beforeEnabled}"
  try
    withOptions (fun _ => parentOn) do
      let insideEnabled ← isTracingEnabledFor `rubyKernelProbe
      IO.println s!"TRACEPARITY inside-exception {insideEnabled}"
      throwError "trace scope restoration probe"
  catch _ => pure ()
  let after ← getOptions
  IO.println s!"TRACEPARITY exception-options-restored {before == after}"
  let afterEnabled ← isTracingEnabledFor `rubyKernelProbe
  IO.println s!"TRACEPARITY after-exception {afterEnabled}"
