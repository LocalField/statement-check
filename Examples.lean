import StatementCheck

/-! # Worked examples

Each expected verdict is checked when this file is built. The last example is a real limit of the checker. -/

/-- info: ACCEPTED (level 2): equivalent by logic and equality, whatever its content means. -/
#guard_msgs in
#check_statement (∀ a b : ℕ, b + a = a + b) against Nat.add_comm

/-- info: ACCEPTED (level 1): equivalent by propositional and quantifier logic, whatever its content means. -/
#guard_msgs in
#check_statement (∀ n : ℕ, ∃ p, Nat.Prime p ∧ n ≤ p) against Nat.exists_infinite_primes

/-- info: WRONG: Lean proves the candidate false, and the reference is a theorem. -/
#guard_msgs in
#check_statement (∀ a b : ℕ, a + b = a) against Nat.add_comm

/-! `True` is provably equivalent to every theorem, so a check that only asked for a proof of equivalence would accept
it. This one does not. -/

/--
info: NO VERDICT: neither accepted nor shown different (separated at 1; budget at 2). This does not mean the candidate is wrong.
-/
#guard_msgs in
#check_statement True against Nat.add_comm

/-! Swapping the quantifiers gives "some prime is at least every natural number", which is false. The checker does not
accept it, but it does not manage to prove it wrong either. -/

/--
info: NOT ACCEPTED: a kernel-checked countermodel shows logic and equality alone cannot make it equivalent. It could still be equivalent because of what its content means.
-/
#guard_msgs in
#check_statement (∃ p, ∀ n : ℕ, n ≤ p ∧ Nat.Prime p) against Nat.exists_infinite_primes
