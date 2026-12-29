import PvsNP

/-- info: 'PvsNP.Machine.run_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PvsNP.Machine.run_mono

/-- info: 'PvsNP.Machine.blind_run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms PvsNP.Machine.blind_run

/-- info: 'PvsNP.Machine.blind_eval' depends on axioms: [propext] -/
#guard_msgs in
#print axioms PvsNP.Machine.blind_eval

/-- info: 'PvsNP.Bound.mono' does not depend on any axioms -/
#guard_msgs in
#print axioms PvsNP.Bound.mono

/-- info: 'PvsNP.Decides.verifies' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PvsNP.Decides.verifies

/-- info: 'PvsNP.p_subset_np' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PvsNP.p_subset_np

/-- info: 'PvsNP.empty_certificate_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PvsNP.empty_certificate_iff

/-- info: 'PvsNP.Machine.flip_run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms PvsNP.Machine.flip_run

/-- info: 'PvsNP.InP.complement_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms PvsNP.InP.complement_mem

/-- info: 'PvsNP.p_subset_coNP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PvsNP.p_subset_coNP

/-- info: 'PvsNP.Examples.first_eval' depends on axioms: [propext] -/
#guard_msgs in
#print axioms PvsNP.Examples.first_eval

/-- info: 'PvsNP.Examples.first_verifies' depends on axioms: [propext] -/
#guard_msgs in
#print axioms PvsNP.Examples.first_verifies

/-- info: 'PvsNP.Examples.empty_fails' depends on axioms: [propext] -/
#guard_msgs in
#print axioms PvsNP.Examples.empty_fails

/-- info: 'PvsNP.Examples.allStrings_in_p' depends on axioms: [propext] -/
#guard_msgs in
#print axioms PvsNP.Examples.allStrings_in_p
