/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import QuantumMacWilliams

/-!
# Axioms of the main results

Fails if the library proof of any of the seven theorems stated in `Challenge.lean` comes to depend
on anything beyond Lean's three standard axioms.
-/

/--
info: 'QuantumMacWilliams.quantum_macwilliams' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuantumMacWilliams.quantum_macwilliams

/--
info: 'QuantumMacWilliams.quantum_macwilliams_inverse' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuantumMacWilliams.quantum_macwilliams_inverse

/--
info: 'QuantumMacWilliams.enumA_nonneg_and_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuantumMacWilliams.enumA_nonneg_and_le

/--
info: 'QuantumMacWilliams.qubit_macwilliams' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuantumMacWilliams.qubit_macwilliams

/--
info: 'QuantumMacWilliams.qubit_macwilliams_inverse' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuantumMacWilliams.qubit_macwilliams_inverse

/--
info: 'QuantumMacWilliams.shor_laflamme' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuantumMacWilliams.shor_laflamme

/--
info: 'QuantumMacWilliams.pauliEnumA_nonneg_and_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuantumMacWilliams.pauliEnumA_nonneg_and_le
