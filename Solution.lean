module

public import WOWII72
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

public section

/-!
# Proved solution

The statement of `Challenge.lean`, proved with the 19-vertex graph `WOWII72.G` from the `WOWII72`
library. Comparator checks that the declaration has exactly the type of its counterpart in
`Challenge.lean` and uses only the permitted axioms.
-/

namespace WrittenOnTheWallII.GraphConjecture72

open SimpleGraph

/--
WOWII Conjecture 72 is false: some finite simple connected graph `G` has
$\operatorname{tree}(G) < ⌈\operatorname{ecc}_{\mathrm{avg}}(G) + \max_v \lambda(v)/3⌉$.
-/
theorem conjecture72 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α) (_h : G.Connected),
      let maxL := (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp)
      ⌈averageEccentricity G + (maxL : ℝ) / 3⌉ ≤ (largestInducedTreeSize G : ℝ) := by
  intro H
  have h := H (Fin 19) WOWII72.G WOWII72.connected
  dsimp only at h
  set maxL := (Finset.univ.image (fun v => indepNeighborsCard WOWII72.G v)).max' (by simp)
  have hL : 4 ≤ maxL :=
    WOWII72.four_le_indepNeighborsCard.trans
      (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ 15)))
  have hA : (70 : ℝ) / 19 ≤ averageEccentricity WOWII72.G := by
    unfold averageEccentricity
    rw [Fintype.card_fin]
    have : (70 : ℝ) ≤ (∑ v : Fin 19, (WOWII72.G.eccent v).toNat : ℕ) := by
      exact_mod_cast WOWII72.seventy_le_sum_eccent
    gcongr
    all_goals first | exact this | norm_num
  have hT : (largestInducedTreeSize WOWII72.G : ℝ) ≤ 5 := by
    exact_mod_cast WOWII72.largestInducedTreeSize_le
  have hL' : (4 : ℝ) ≤ maxL := by exact_mod_cast hL
  have h5 : ((5 : ℤ) : ℝ) < averageEccentricity WOWII72.G + (maxL : ℝ) / 3 := by
    push_cast
    linarith
  have h6 : (6 : ℤ) ≤ ⌈averageEccentricity WOWII72.G + (maxL : ℝ) / 3⌉ := Int.lt_ceil.mpr h5
  have h6' : (6 : ℝ) ≤ (⌈averageEccentricity WOWII72.G + (maxL : ℝ) / 3⌉ : ℝ) := by
    exact_mod_cast h6
  linarith

end WrittenOnTheWallII.GraphConjecture72
