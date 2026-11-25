module

public import WOWII72.Defs
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

public section

/-!
# A 19-vertex counterexample to Written on the Wall II Conjecture 72

The graph `G` has vertices `0, …, 18`. Vertices `0, …, 12` form a clique `Q`; each of them is also
adjacent to `13` and `14`. The vertex `15` is adjacent to `13, 14, 16, 17`, and `18` is adjacent to
`16` and `17`. So `G` consists of two 4-cycles `15–13–x–14` and `15–16–18–17` through `15`, with
`x` replaced by the clique `Q` of 13 twins.

* `G` is connected: every vertex is within distance two of `15`.
* The neighbourhood of `15` contains the independent set `{13, 14, 16, 17}`, so `maxL ≥ 4`.
* The eccentricities sum to at least `70`: a distance table `d` that changes by at most one along
  every edge bounds every distance from below.
* Every induced tree has at most `5` vertices: it contains at most one vertex of `Q` (two of them
  and a third vertex would span a triangle), so six vertices would include five of `13, …, 18`;
  such a set contains a 4-cycle, or misses `15` and is disconnected.

Hence `⌈70/19 + 4/3⌉ = 6 > 5`.
-/

open SimpleGraph Finset

namespace WOWII72

/-- Adjacency of the counterexample. -/
abbrev adjP (i j : Fin 19) : Prop :=
  i ≠ j ∧
    ((i.val < 13 ∧ j.val < 13) ∨ (i.val < 13 ∧ (j.val = 13 ∨ j.val = 14)) ∨
      (j.val < 13 ∧ (i.val = 13 ∨ i.val = 14)) ∨
      (i.val = 15 ∧ (j.val = 13 ∨ j.val = 14 ∨ j.val = 16 ∨ j.val = 17)) ∨
      (j.val = 15 ∧ (i.val = 13 ∨ i.val = 14 ∨ i.val = 16 ∨ i.val = 17)) ∨
      (i.val = 18 ∧ (j.val = 16 ∨ j.val = 17)) ∨ (j.val = 18 ∧ (i.val = 16 ∨ i.val = 17)))

lemma adjP_symm : ∀ i j : Fin 19, adjP i j → adjP j i := by decide +kernel

/-- The 19-vertex counterexample. -/
def G : SimpleGraph (Fin 19) where
  Adj := adjP
  symm := by first | exact fun i j h => adjP_symm i j h | exact ⟨fun i j h => adjP_symm i j h⟩
  loopless := by first | exact fun i h => h.1 rfl | exact ⟨fun i h => h.1 rfl⟩

instance : DecidableRel G.Adj := inferInstanceAs (DecidableRel adjP)

/-! ### Connectivity -/

lemma near_center : ∀ v : Fin 19, v = 15 ∨ G.Adj 15 v ∨ ∃ w, G.Adj 15 w ∧ G.Adj w v := by
  decide +kernel

lemma connected : G.Connected := by
  have h : ∀ v, G.Reachable 15 v := by
    intro v
    rcases near_center v with rfl | h | ⟨w, h1, h2⟩
    · exact Reachable.refl _
    · exact h.reachable
    · exact h1.reachable.trans h2.reachable
  exact (connected_iff_exists_forall_reachable G).mpr ⟨15, h⟩

/-! ### Local independence -/

lemma four_le_indepNeighborsCard : 4 ≤ indepNeighborsCard G 15 := by
  classical
  let t : Finset (G.neighborSet 15) :=
    {⟨13, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩}
  have ht : (G.induce (G.neighborSet 15)).IsIndepSet (t : Set (G.neighborSet 15)) := by
    intro x hx y hy hxy
    simp only [t, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | (simp only [comap_adj, Function.Embedding.coe_subtype]; decide)
  have hcard : #t = 4 := by decide
  unfold indepNeighborsCard
  rw [← hcard]
  exact ht.card_le_indepNum

/-! ### Eccentricities -/

/-- Vertex classes: the clique, `13–14`, `15`, `16–17`, `18`. -/
def cls (i : Fin 19) : ℕ :=
  if i.val < 13 then 0 else if i.val ≤ 14 then 1 else if i.val = 15 then 2
  else if i.val ≤ 17 then 3 else 4

/-- Distances between distinct vertices of the given classes. -/
def tab : ℕ → ℕ → ℕ
  | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4
  | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 1 | 1, 3 => 2 | 1, 4 => 3
  | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 2
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 2 | 3, 4 => 1
  | 4, 0 => 4 | 4, 1 => 3 | 4, 2 => 2 | 4, 3 => 1 | 4, 4 => 0
  | _, _ => 0

/-- The distance table. -/
def d (s w : Fin 19) : ℕ := if s = w then 0 else tab (cls s) (cls w)

lemma d_self (s : Fin 19) : d s s = 0 := by simp [d]

lemma d_lipschitz : ∀ s x y : Fin 19, G.Adj x y → d s y ≤ d s x + 1 := by decide +kernel

lemma sum_sup_d : ∑ s : Fin 19, univ.sup (d s) = 70 := by decide +kernel

/-- A function that grows by at most one along each edge bounds the length of every walk. -/
lemma le_of_walk {V : Type*} {H : SimpleGraph V} (f : V → ℕ)
    (hf : ∀ x y, H.Adj x y → f y ≤ f x + 1) :
    ∀ {u v : V} (p : H.Walk u v), f v ≤ f u + p.length
  | _, _, .nil => by simp
  | _, _, .cons h p => by
    have h1 := le_of_walk f hf p
    have h2 := hf _ _ h
    rw [Walk.length_cons]
    omega

lemma d_le_edist (s w : Fin 19) : (d s w : ℕ∞) ≤ G.edist s w := by
  obtain ⟨p, hp⟩ := connected.exists_walk_length_eq_edist s w
  have := le_of_walk (d s) (d_lipschitz s) p
  rw [d_self, zero_add] at this
  rw [← hp]
  exact_mod_cast this

lemma sup_d_le_eccent_toNat (s : Fin 19) : univ.sup (d s) ≤ (G.eccent s).toNat := by
  have hfin : G.eccent s ≠ ⊤ :=
    ne_top_of_le_ne_top (connected_iff_ediam_ne_top.mp connected) eccent_le_ediam
  obtain ⟨w, -, hw⟩ := exists_mem_eq_sup (univ : Finset (Fin 19)) univ_nonempty (d s)
  have h : (d s w : ℕ∞) ≤ G.eccent s := (d_le_edist s w).trans edist_le_eccent
  rw [hw]
  rw [← ENat.natCast_toNat hfin] at h
  exact_mod_cast h

lemma seventy_le_sum_eccent : 70 ≤ ∑ v : Fin 19, (G.eccent v).toNat := by
  rw [← sum_sup_d]
  exact sum_le_sum fun s _ => sup_d_le_eccent_toNat s

/-! ### Induced trees -/

/-- Four distinct vertices around a 4-cycle rule out acyclicity. -/
lemma not_isAcyclic_of_square {V : Type*} {H : SimpleGraph V} {a b c e : V}
    (hab : H.Adj a b) (hbc : H.Adj b c) (hce : H.Adj c e) (hea : H.Adj e a)
    (h1 : a ≠ c) (h2 : b ≠ e) : ¬ H.IsAcyclic := by
  intro hac
  have n1 := hab.ne; have n2 := hbc.ne; have n3 := hce.ne; have n4 := hea.ne
  have hp : (Walk.cons hbc (Walk.cons hce (Walk.cons hea Walk.nil))).IsPath := by
    simp only [Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or]
    refine ⟨⟨n2, h2, n1.symm⟩, ⟨n3, h1.symm⟩, ?_⟩
    simpa using n4
  have hc : (Walk.cons hab (Walk.cons hbc (Walk.cons hce (Walk.cons hea Walk.nil)))).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨hp, ?_⟩
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Sym2.eq_iff]
    intro h
    rcases h with (⟨h, -⟩ | ⟨h, -⟩) | (⟨h, -⟩ | ⟨-, h⟩) | (⟨-, h⟩ | ⟨-, h⟩) <;>
      first
        | exact n1 h | exact n1 h.symm | exact n2 h | exact n2 h.symm | exact n3 h
        | exact n3 h.symm | exact n4 h | exact n4 h.symm | exact h1 h | exact h1 h.symm
        | exact h2 h
  exact hac _ hc

lemma clique_adj_lt : ∀ x y : Fin 19, x.val < 13 → y.val < 15 → x ≠ y → G.Adj x y := by decide +kernel

lemma nbr_of_clique_lt : ∀ q z : Fin 19, q.val < 13 → G.Adj q z → z.val < 15 := by decide +kernel

lemma side_closed : ∀ x y : Fin 19, x.val ≤ 14 → G.Adj x y → y ≠ 15 → y.val ≤ 14 := by decide +kernel

/-- A walk inside the induced graph on a set without `15` cannot leave `{0, …, 14}`. -/
lemma stays {s : Finset (Fin 19)} (h15 : (15 : Fin 19) ∉ s) :
    ∀ {u v : (s : Set (Fin 19))} (_p : (G.induce (s : Set (Fin 19))).Walk u v),
      u.val.val ≤ 14 → v.val.val ≤ 14
  | _, _, .nil, h => h
  | _, _, @Walk.cons _ _ _ x _ hadj p, h => by
    have hx : x.val ≠ 15 := fun h' => h15 (by have := x.2; rw [h'] at this; simpa using this)
    exact stays h15 p (side_closed _ _ h hadj hx)

/-- In an induced tree on at least three vertices, at most one vertex lies in the clique. -/
lemma clique_card_le_one (s : Finset (Fin 19)) (hT : (G.induce (s : Set (Fin 19))).IsTree)
    (h3 : 3 ≤ s.card) : (s.filter fun v => v.val < 13).card ≤ 1 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨q1, hq1, q2, hq2, hne⟩ := one_lt_card.mp hcon
  simp only [mem_filter] at hq1 hq2
  -- a third vertex of `s`
  obtain ⟨z0, hz0, hz0ne⟩ : ∃ z ∈ s, z ≠ q1 ∧ z ≠ q2 := by
    by_contra h
    push Not at h
    have : s ⊆ {q1, q2} := fun z hz => by
      by_cases h1 : z = q1
      · simp [h1]
      · simp [h z hz h1]
    have := card_le_card this
    have := card_le_two (a := q1) (b := q2)
    omega
  -- walk from `q1` to `z0` leaves `{q1, q2}` through an edge
  obtain ⟨p⟩ := hT.connected.preconnected ⟨q1, by simpa using hq1.1⟩ ⟨z0, by simpa using hz0⟩
  obtain ⟨dt, -, hd1, hd2⟩ := p.exists_boundary_dart
    {x | x.val = q1 ∨ x.val = q2} (Or.inl rfl) (by simp only [Set.mem_ofPred_eq, not_or]; exact hz0ne)
  have hadj : G.Adj dt.fst.val dt.snd.val := dt.adj
  simp only [Set.mem_ofPred_eq, not_or] at hd1 hd2
  set q := dt.fst.val
  set z := dt.snd.val
  have hq13 : q.val < 13 := by
    rcases hd1 with h | h
    · rw [h]; exact hq1.2
    · rw [h]; exact hq2.2
  have hz15 : z.val < 15 := nbr_of_clique_lt q z hq13 hadj
  -- `q1`, `q2`, `z` span a triangle in the induced graph
  have hcl : ¬ (G.induce (s : Set (Fin 19))).CliqueFree 3 := by
    intro hfree
    apply hfree {⟨q1, by simpa using hq1.1⟩, ⟨q2, by simpa using hq2.1⟩, dt.snd}
    rw [is3Clique_triple_iff]
    refine ⟨?_, ?_, ?_⟩
    · exact clique_adj_lt q1 q2 hq1.2 (by omega) hne
    · exact clique_adj_lt q1 z hq1.2 hz15 (Ne.symm hd2.1)
    · exact clique_adj_lt q2 z hq2.2 hz15 (Ne.symm hd2.2)
  exact hcl (hT.isAcyclic.cliqueFree le_rfl)

/-- The vertices outside the clique. -/
def N6 : Finset (Fin 19) := {13, 14, 15, 16, 17, 18}

lemma mem_N6_of_ge {v : Fin 19} (h : ¬ v.val < 13) : v ∈ N6 := by
  have := v.isLt
  simp only [N6, mem_insert, mem_singleton, Fin.ext_iff]
  omega

lemma card_N6 : N6.card = 6 := by decide

/-- A set with at most one clique vertex, missing `x ∈ N6`, has at most `1 + 5` vertices, and at
most `1 + 4` if it also misses `y ≠ x` in `N6`. -/
lemma subset_split {s : Finset (Fin 19)} {x : Fin 19} (hx : x ∉ s) :
    s ⊆ (s.filter fun v => v.val < 13) ∪ N6.erase x := by
  intro v hv
  by_cases h : v.val < 13
  · exact mem_union_left _ (mem_filter.mpr ⟨hv, h⟩)
  · exact mem_union_right _ (mem_erase.mpr ⟨fun e => hx (e ▸ hv), mem_N6_of_ge h⟩)

lemma card_le_of_missing_two {s : Finset (Fin 19)} (hQ : (s.filter fun v => v.val < 13).card ≤ 1)
    {x y : Fin 19} (hx : x ∈ N6) (hy : y ∈ N6) (hxy : x ≠ y) (hxs : x ∉ s) (hys : y ∉ s) :
    s.card ≤ 5 := by
  have hsub : s ⊆ (s.filter fun v => v.val < 13) ∪ (N6.erase x).erase y := by
    intro v hv
    rcases mem_union.mp (subset_split hxs hv) with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_erase.mpr ⟨fun e => hys (e ▸ hv), h⟩)
  have h1 := card_le_card hsub
  have h2 := card_union_le (s.filter fun v => v.val < 13) ((N6.erase x).erase y)
  rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hxy, hy⟩), card_erase_of_mem hx, card_N6] at h2
  omega

lemma exists_clique_of_missing {s : Finset (Fin 19)} {x : Fin 19} (hx : x ∈ N6) (hxs : x ∉ s)
    (h6 : 6 ≤ s.card) : ∃ q ∈ s, q.val < 13 := by
  have h1 := card_le_card (subset_split hxs)
  have h2 := card_union_le (s.filter fun v => v.val < 13) (N6.erase x)
  rw [card_erase_of_mem hx, card_N6] at h2
  obtain ⟨q, hq⟩ := card_pos.mp (show 0 < (s.filter fun v => v.val < 13).card by omega)
  exact ⟨q, (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩

/-- Every induced tree has at most five vertices. -/
lemma card_le_five (s : Finset (Fin 19)) (hT : (G.induce (s : Set (Fin 19))).IsTree) :
    s.card ≤ 5 := by
  classical
  by_contra hbig
  push Not at hbig
  have hQ := clique_card_le_one s hT (by omega)
  have hacyc := hT.isAcyclic
  have sq : ∀ {a b c e : Fin 19} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (he : e ∈ s),
      G.Adj a b → G.Adj b c → G.Adj c e → G.Adj e a → a ≠ c → b ≠ e → False := by
    intro a b c e ha hb hc he h1 h2 h3 h4 h5 h6
    exact not_isAcyclic_of_square (H := G.induce (s : Set (Fin 19)))
      (a := ⟨a, by simpa using ha⟩) (b := ⟨b, by simpa using hb⟩) (c := ⟨c, by simpa using hc⟩)
      (e := ⟨e, by simpa using he⟩) h1 h2 h3 h4 (fun h => h5 (congrArg Subtype.val h))
      (fun h => h6 (congrArg Subtype.val h)) hacyc
  -- at most one vertex of `N6` is missing
  have two : ∀ x y : Fin 19, x ∈ N6 → y ∈ N6 → x ≠ y → x ∉ s → y ∉ s → False :=
    fun x y hx hy hxy hxs hys => by
      have := card_le_of_missing_two hQ hx hy hxy hxs hys
      omega
  have mem : ∀ x : Fin 19, x ∈ N6 → x ∉ s → ∀ y : Fin 19, y ∈ N6 → x ≠ y → y ∈ s :=
    fun x hx hxs y hy hxy => by
      by_contra hys
      exact two x y hx hy hxy hxs hys
  by_cases h15 : (15 : Fin 19) ∈ s
  · by_cases hB : (16 : Fin 19) ∈ s ∧ (17 : Fin 19) ∈ s ∧ (18 : Fin 19) ∈ s
    · -- the 4-cycle `15–16–18–17`
      exact sq h15 hB.1 hB.2.2 hB.2.1 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · -- one of `16, 17, 18` is missing, so `13, 14` and a clique vertex `q` are present
      obtain ⟨x, hx, hxs⟩ : ∃ x ∈ ({16, 17, 18} : Finset (Fin 19)), x ∉ s := by
        by_contra h
        push Not at h
        exact hB ⟨h 16 (by decide), h 17 (by decide), h 18 (by decide)⟩
      have hxN : x ∈ N6 := by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      have hx13 : x ≠ 13 := by
        simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> decide
      have hx14 : x ≠ 14 := by
        simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> decide
      have h13 := mem x hxN hxs 13 (by decide) hx13
      have h14 := mem x hxN hxs 14 (by decide) hx14
      obtain ⟨q, hqs, hq13⟩ := exists_clique_of_missing hxN hxs (by omega)
      have hq1 : q ≠ 13 := by intro h; subst h; simp at hq13
      have hq2 : q ≠ 14 := by intro h; subst h; simp at hq13
      have hq3 : (15 : Fin 19) ≠ q := by intro h; subst h; simp at hq13
      exact sq h15 h13 hqs h14 (by decide)
        (clique_adj_lt q 13 hq13 (by decide) hq1).symm (clique_adj_lt q 14 hq13 (by decide) hq2)
        (by decide) hq3 (by decide)
  · -- without `15` the vertices `q` and `18` are not connected
    have h18 := mem 15 (by decide) h15 18 (by decide) (by decide)
    obtain ⟨q, hqs, hq13⟩ := exists_clique_of_missing (by decide) h15 (by omega)
    obtain ⟨p⟩ := hT.connected.preconnected ⟨q, by simpa using hqs⟩ ⟨18, by simpa using h18⟩
    have := stays h15 p (show q.val ≤ 14 by omega)
    simp at this

lemma largestInducedTreeSize_le : largestInducedTreeSize G ≤ 5 := by
  unfold largestInducedTreeSize
  apply csSup_le'
  rintro n ⟨s, rfl, hs⟩
  exact card_le_five s hs

end WOWII72
