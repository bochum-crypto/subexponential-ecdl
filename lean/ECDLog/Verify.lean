import ECDLog.EC.PointAdd
import ECDLog.Master.EllipticCurve
import ECDLog.Mult.Network

/-!
# Axiom checks for the main theorems

Each check below fails the build unless the theorem depends on exactly the three standard axioms
`propext`, `Classical.choice` and `Quot.sound`. A proof using `sorry` would add `sorryAx` to that
list, and a declared axiom or `native_decide` would add its own entry.
-/

/--
info: 'ECDLog.mulLang_hasParsimoniousEncoding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECDLog.mulLang_hasParsimoniousEncoding

/--
info: 'ECDLog.EC.addLang_hasParsimoniousEncoding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECDLog.EC.addLang_hasParsimoniousEncoding

/--
info: 'ECDLog.EC.sumLang_hasParsimoniousEncoding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECDLog.EC.sumLang_hasParsimoniousEncoding

/-! ### The master theorem -/

/--
info: 'ECDLog.BTN.searchProg_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECDLog.BTN.searchProg_spec

/--
info: 'ECDLog.Master.factorBaseLang_hasCompactEncoding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECDLog.Master.factorBaseLang_hasCompactEncoding

/--
info: 'ECDLog.Master.decompLang_hasMultigraphEncoding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECDLog.Master.decompLang_hasMultigraphEncoding

/--
info: 'ECDLog.Master.DecompOracle.ofSolver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECDLog.Master.DecompOracle.ofSolver

/--
info: 'ECDLog.Master.trial_success' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECDLog.Master.trial_success

/--
info: 'ECDLog.Master.dlog_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECDLog.Master.dlog_spec

/--
info: 'ECDLog.EC.groupOpLang_pointWord_hasEncoding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECDLog.EC.groupOpLang_pointWord_hasEncoding

/--
info: 'ECDLog.EC.dlog_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ECDLog.EC.dlog_spec
