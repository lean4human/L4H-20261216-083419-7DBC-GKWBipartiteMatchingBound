import Mathlib

open Filter Topology
open scoped Classical

abbrev GKWPoint (q d : ℕ) := Fin d → Fin q

def gkwCube {q d : ℕ} (B : Set (GKWPoint q d)) (r : ℕ) : Prop :=
  ∃ (S : Finset (Fin d)) (a : GKWPoint q d),
    S.card = r ∧ B = {x | ∀ i, i ∉ S → x i = a i}

def gkwPartitions (q d : ℕ) (D : Set ℕ) (A : Set (GKWPoint q d)) :=
  {P : Set (Set (GKWPoint q d)) |
    (∀ B ∈ P, ∃ r ∈ D, gkwCube B r) ∧
    P.Pairwise Disjoint ∧ ⋃₀ P = A}

noncomputable def gkwF (q d : ℕ) (D : Set ℕ) : ℝ :=
  (gkwPartitions q d D Set.univ).ncard

noncomputable def gkwN (d : ℕ) : ℝ := (2 : ℝ)^(d-1)

def wishpool_target_prop : Prop :=
  ∀ b q : ℕ, 1 ≤ q → ∀ E : Finset (Fin b × Fin b),
    (∀ i, (E.filter fun e => e.1 = i).card ≤ q) →
    (∀ j, (E.filter fun e => e.2 = j).card ≤ q) →
    let a := (b*q - E.card + q-1) / q
    let M := E.powerset.filter fun S : Finset (Fin b × Fin b) =>
      (∀ e ∈ S, ∀ f ∈ S, e.1 = f.1 ∨ e.2 = f.2 → e = f) ∧ b ≤ S.card + a
    ((q:ℝ)/Real.exp 1)^b * Real.exp (-(a:ℝ)*(1 + Real.log q)) ≤ (M.card : ℝ)
