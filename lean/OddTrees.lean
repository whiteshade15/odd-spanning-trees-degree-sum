import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Theorem B of `FULL.md`: odd spanning trees when `d(u)+d(v) ≥ n-2` and some vertex has degree
at most `n/2-2`. -/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace OddTrees

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `G` has a spanning tree all of whose vertices have odd degree. -/
def HasOST : Prop :=
  ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ v, Odd (T.neighborSet v).ncard

/-- `G` has a bridge `ab` whose removal leaves two components (that of `a` and that of `b`),
both of even order. -/
def HasEvenBridge : Prop :=
  ∃ a b : V, G.Adj a b ∧ ¬ (G.deleteEdges {s(a, b)}).Reachable a b ∧
    Even {x | (G.deleteEdges {s(a, b)}).Reachable a x}.ncard ∧
    Even {x | (G.deleteEdges {s(a, b)}).Reachable b x}.ncard

/-- Trees grown one leaf at a time, with their degree function. -/
inductive Grow : Finset V → (V → ℕ) → Prop
  | single (v : V) : Grow {v} (fun _ => 0)
  | step {S : Finset V} {d : V → ℕ} {u w : V} : Grow S d → u ∈ S → w ∉ S → G.Adj u w →
      Grow (insert w S) (fun v => d v + (if v = u then 1 else 0) + (if v = w then 1 else 0))

variable {G}

theorem Grow.zero {S : Finset V} {d : V → ℕ} (h : Grow G S d) : ∀ v ∉ S, d v = 0 := by
  induction h with
  | single v => simp
  | @step S d u w h hu hw ha ih =>
    intro v hv
    simp only [mem_insert, not_or] at hv
    have : v ≠ u := fun e => hv.2 (e ▸ hu)
    simp [ih v hv.2, hv.1, this]

theorem Grow.sum {S : Finset V} {d : V → ℕ} (h : Grow G S d) : ∑ v, d v + 2 = 2 * S.card := by
  induction h with
  | single v => simp
  | @step S d u w h hu hw ha ih =>
    rw [card_insert_of_notMem hw]
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    omega

theorem Grow.star {S : Finset V} {d : V → ℕ} (h : Grow G S d) {u : V} (hu : u ∈ S)
    (L : Finset V) (hL : ∀ w ∈ L, w ∉ S ∧ G.Adj u w) :
    Grow G (S ∪ L) (fun v => d v + (if v = u then L.card else 0) + (if v ∈ L then 1 else 0)) := by
  induction L using Finset.induction_on with
  | empty => simpa using h
  | @insert w L hw ih =>
    have h1 := ih (fun x hx => hL x (mem_insert_of_mem hx))
    have h2 := hL w (mem_insert_self _ _)
    have h3 : w ∉ S ∪ L := by simp [h2.1, hw]
    have h4 := Grow.step h1 (mem_union_left L hu) h3 h2.2
    have e1 : insert w (S ∪ L) = S ∪ insert w L := by ext x; simp
    rw [e1] at h4
    convert h4 using 2 with v
    rw [card_insert_of_notMem hw]
    by_cases hv : v = w
    · subst hv
      have : v ≠ u := fun e => h2.1 (e ▸ hu)
      simp [this, hw]
    · by_cases hvu : v = u
      · subst hvu
        have : v ∉ L := fun e => (hL v (mem_insert_of_mem e)).1 hu
        simp [hv, this]; omega
      · simp [hv, hvu]

theorem Grow.realize {S : Finset V} {d : V → ℕ} (h : Grow G S d) :
    ∃ T : SimpleGraph V, T ≤ G ∧ (∀ u v, T.Adj u v → u ∈ S ∧ v ∈ S) ∧
      (∀ u ∈ S, ∀ v ∈ S, T.Reachable u v) ∧ ∀ v, (T.neighborSet v).ncard = d v := by
  induction h with
  | single v =>
    refine ⟨⊥, bot_le, by simp, ?_, ?_⟩
    · intro a ha b hb
      simp only [mem_singleton] at ha hb
      subst ha; subst hb; exact SimpleGraph.Reachable.refl _
    · intro w
      have : (⊥ : SimpleGraph V).neighborSet w = ∅ := by ext; simp
      simp [this]
  | @step S d u w h hu hw ha ih =>
    obtain ⟨T, hT, hS, hR, hd⟩ := ih
    have huw : u ≠ w := ha.ne
    let T' : SimpleGraph V :=
      { Adj := fun a b => T.Adj a b ∨ (a = u ∧ b = w) ∨ (a = w ∧ b = u)
        symm := ⟨by rintro a b (h | h | h)
                    · exact Or.inl h.symm
                    · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
                    · exact Or.inr (Or.inl ⟨h.2, h.1⟩)⟩
        loopless := ⟨by rintro a (h | h | h)
                        · exact T.loopless.irrefl a h
                        · exact huw (h.1.symm.trans h.2)
                        · exact huw (h.2.symm.trans h.1)⟩ }
    have hTT' : T ≤ T' := fun a b h => Or.inl h
    have huw' : T'.Adj u w := Or.inr (Or.inl ⟨rfl, rfl⟩)
    refine ⟨T', ?_, ?_, ?_, ?_⟩
    · rintro a b (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hT h
      · exact ha
      · exact ha.symm
    · rintro a b (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨mem_insert_of_mem (hS a b h).1, mem_insert_of_mem (hS a b h).2⟩
      · exact ⟨mem_insert_of_mem hu, mem_insert_self _ _⟩
      · exact ⟨mem_insert_self _ _, mem_insert_of_mem hu⟩
    · have key : ∀ a ∈ insert w S, T'.Reachable u a := by
        intro a h
        rcases mem_insert.1 h with rfl | h
        · exact huw'.reachable
        · exact (hR u hu a h).mono hTT'
      intro a h1 b h2
      exact (key a h1).symm.trans (key b h2)
    · intro v
      have hwT : ∀ x, ¬ T.Adj x w := fun x h => hw (hS _ _ h).2
      by_cases h1 : v = u
      · subst h1
        have e : T'.neighborSet v = insert w (T.neighborSet v) := by
          ext x
          simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff]
          constructor
          · rintro (h | h | h)
            · exact Or.inr h
            · exact Or.inl h.2
            · exact absurd h.1 huw
          · rintro (rfl | h)
            · exact huw'
            · exact Or.inl h
        rw [e, Set.ncard_insert_of_notMem (hwT v) (Set.toFinite _), hd]
        simp [huw]
      · by_cases h2 : v = w
        · subst h2
          have e : T'.neighborSet v = {u} := by
            ext x
            simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
            constructor
            · rintro (h | h | h)
              · exact absurd h.symm (hwT x)
              · exact absurd h.1 h1
              · exact h.2
            · rintro rfl
              exact huw'.symm
          rw [e, Set.ncard_singleton]
          simp [h1, h.zero v hw]
        · have e : T'.neighborSet v = T.neighborSet v := by
            ext x
            simp only [SimpleGraph.mem_neighborSet]
            constructor
            · rintro (h | h | h)
              · exact h
              · exact absurd h.1 h1
              · exact absurd h.1 h2
            · exact fun h => Or.inl h
          rw [e, hd]; simp [h1, h2]

variable (G) in
/-- `S` is the vertex set of a subtree of `G` with all degrees odd. -/
def OddT (S : Finset V) : Prop := ∃ d, Grow G S d ∧ ∀ v ∈ S, Odd (d v)

theorem OddT.star (c : V) (L : Finset V) (hL : Odd L.card) (h : ∀ w ∈ L, G.Adj c w) :
    OddT G ({c} ∪ L) := by
  refine ⟨_, (Grow.single c).star (mem_singleton_self c) L
    (fun w hw => ⟨by simpa using (h w hw).ne', h w hw⟩), ?_⟩
  intro v hv
  by_cases h1 : v = c
  · subst h1
    have : v ∉ L := fun h2 => (h v h2).ne rfl
    simpa [this] using hL
  · have : v ∈ L := by simpa [h1] using hv
    simp [h1, this]

theorem OddT.grow {S : Finset V} (hS : OddT G S) (u : V) (hu : u ∈ S) (L : Finset V)
    (hL : Even L.card) (h : ∀ w ∈ L, w ∉ S ∧ G.Adj u w) : OddT G (S ∪ L) := by
  obtain ⟨d, hd, ho⟩ := hS
  refine ⟨_, hd.star hu L h, ?_⟩
  intro v hv
  by_cases h1 : v ∈ L
  · have h2 : v ≠ u := (h v h1).2.ne'
    simp [hd.zero v (h v h1).1, h1, h2]
  · have h3 : v ∈ S := by simpa [h1] using hv
    by_cases h2 : v = u
    · subst h2
      simpa [h1] using (ho v h3).add_even hL
    · simpa [h1, h2] using ho v h3

theorem OddT.even {S : Finset V} (hS : OddT G S) : Even S.card := by
  obtain ⟨d, hd, ho⟩ := hS
  have h1 := hd.sum
  have h2 : ∑ v, d v = ∑ v ∈ S, d v := by
    symm; apply sum_subset (subset_univ S); intro v _ hv; exact hd.zero v hv
  have h3 : Even (∑ v ∈ S, d v) := by rw [← h2]; exact ⟨S.card - 1, by omega⟩
  rw [Finset.even_sum_iff_even_card_odd, filter_true_of_mem ho] at h3
  exact h3

theorem OddT.hasOST (h : OddT G univ) : HasOST G := by
  classical
  obtain ⟨d, hd, ho⟩ := h
  obtain ⟨T, hT, -, hR, hdeg⟩ := hd.realize
  refine ⟨T, hT, ?_, fun v => by rw [hdeg]; exact ho v (mem_univ v)⟩
  have hne : Nonempty V := by
    have := hd.sum
    by_contra hh
    rw [not_nonempty_iff] at hh
    simp at this
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v => hR u (mem_univ u) v (mem_univ v)⟩, ?_⟩
  have h1 := T.sum_degrees_eq_twice_card_edges
  have h2 : ∀ v, T.degree v = d v := by
    intro v
    rw [← hdeg v, ← SimpleGraph.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card',
      Set.toFinset_card]
  simp only [h2] at h1
  have h3 := hd.sum
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  rw [card_univ] at h3
  omega

/-- A cut with exactly one edge and two even sides gives an even bridge. -/
theorem evenBridge_of_cut (hG : G.Connected) (hn : Even (Fintype.card V)) (S : Finset V)
    (hS : Even S.card) (a b : V) (ha : a ∈ S) (hb : b ∉ S) (hab : G.Adj a b)
    (hcut : ∀ x ∈ S, ∀ y, y ∉ S → G.Adj x y → x = a ∧ y = b) : HasEvenBridge G := by
  classical
  set H := G.deleteEdges {s(a, b)} with hH
  have hstay : ∀ x y, H.Adj x y → (x ∈ S ↔ y ∈ S) := by
    intro x y h
    rw [hH, SimpleGraph.deleteEdges_adj] at h
    obtain ⟨h1, h2⟩ := h
    constructor
    · intro hx; by_contra hy
      obtain ⟨rfl, rfl⟩ := hcut x hx y hy h1
      exact h2 rfl
    · intro hy; by_contra hx
      obtain ⟨rfl, rfl⟩ := hcut y hy x hx h1.symm
      exact h2 (by simp [Sym2.eq_swap])
  have hreach : ∀ x y, H.Reachable x y → (x ∈ S ↔ y ∈ S) := by
    rintro x y ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hstay _ _ h).trans ih
  have hall : ∀ x, H.Reachable a x ∨ H.Reachable b x := by
    intro x
    obtain ⟨p⟩ := hG.preconnected x a
    induction p with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons u v w h p ih =>
      by_cases he : s(u, v) = s(w, b)
      · rw [Sym2.eq_iff] at he
        rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl (SimpleGraph.Reachable.refl _)
        · exact Or.inr (SimpleGraph.Reachable.refl _)
      · have h' : H.Adj v u := by
          rw [hH, SimpleGraph.deleteEdges_adj]
          exact ⟨h.symm, fun e => he (by rw [Sym2.eq_swap]; exact e)⟩
        exact (ih ha hab hcut hH hstay hreach).imp (·.trans h'.reachable) (·.trans h'.reachable)
  have e1 : {x | H.Reachable a x} = (S : Set V) := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_coe]
    exact ⟨fun h => (hreach _ _ h).1 ha, fun h => (hall x).resolve_right
      (fun h' => hb ((hreach _ _ h').2 h))⟩
  have e2 : {x | H.Reachable b x} = ((Sᶜ : Finset V) : Set V) := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_coe, mem_compl]
    exact ⟨fun h h' => hb ((hreach _ _ h).2 h'), fun h => (hall x).resolve_left
      (fun h' => h ((hreach _ _ h').1 ha))⟩
  refine ⟨a, b, hab, fun h => hb ((hreach _ _ h).1 ha), ?_, ?_⟩
  · rw [← hH, e1, Set.ncard_coe_finset]; exact hS
  · rw [← hH, e2, Set.ncard_coe_finset, card_compl]
    have := card_le_univ S
    obtain ⟨i, hi⟩ := hn; obtain ⟨j, hj⟩ := hS
    exact ⟨i - j, by omega⟩


/-! ### The extension lemma -/

/-- Neighbours of `v` outside `S`. -/
def out (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : Finset V :=
  univ.filter (fun w => w ∉ S ∧ G.Adj v w)

theorem mem_out {S : Finset V} {v w : V} : w ∈ out G S v ↔ w ∉ S ∧ G.Adj v w := by simp [out]

theorem degree_le_out (S : Finset V) (v : V) :
    G.degree v ≤ (out G S v).card + (S.filter (fun w => G.Adj v w)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro w hw
  rw [SimpleGraph.mem_neighborFinset] at hw
  by_cases h : w ∈ S <;> simp [out, h, hw]

/-- The hypotheses of Theorem B around the vertex `l` of small degree. -/
structure Setup (G : SimpleGraph V) [DecidableRel G.Adj] (l : V) : Prop where
  conn : G.Connected
  even : Even (Fintype.card V)
  ten : 10 ≤ Fintype.card V
  ore : ∀ u v, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v + 2
  small : 2 * G.degree l + 4 ≤ Fintype.card V

/-- The closed neighbourhood of `l`. -/
def ball (G : SimpleGraph V) [DecidableRel G.Adj] (l : V) : Finset V :=
  insert l (G.neighborFinset l)

theorem mem_ball {l v : V} : v ∈ ball G l ↔ v = l ∨ G.Adj l v := by simp [ball]

theorem card_ball (l : V) : (ball G l).card = G.degree l + 1 := by
  rw [ball, card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree]

theorem Setup.deg {l : V} (h : Setup G l) {q : V} (hq : q ∉ ball G l) :
    Fintype.card V ≤ G.degree q + G.degree l + 2 := by
  rw [mem_ball, not_or] at hq
  have := h.ore l q (Ne.symm hq.1) hq.2
  omega

/-- Lemma 1. -/
theorem Setup.extend {l : V} (h : Setup G l) : ∀ (n : ℕ) (S : Finset V),
    Fintype.card V - S.card = n → OddT G S → ball G l ⊆ S → G.degree l + 3 ≤ S.card →
    HasOST G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn hS hB hc
    by_cases hex : ∃ s ∈ S, 2 ≤ (out G S s).card
    · obtain ⟨s, hs, h2⟩ := hex
      obtain ⟨L, hL, hL2⟩ := exists_subset_card_eq h2
      have hL' : ∀ w ∈ L, w ∉ S ∧ G.Adj s w := fun w hw => mem_out.1 (hL hw)
      have hdis : Disjoint S L := by
        rw [disjoint_left]; exact fun a h1 h2 => (hL' a h2).1 h1
      have hcard : (S ∪ L).card = S.card + 2 := by rw [card_union_of_disjoint hdis, hL2]
      have hle := card_le_univ (S ∪ L)
      exact ih _ (by omega) (S ∪ L) rfl (hS.grow s hs L (by rw [hL2]; exact even_two) hL')
        (hB.trans subset_union_left) (by omega)
    · push Not at hex
      by_cases hu : S = univ
      · subst hu; exact hS.hasOST
      exfalso
      have hle := card_le_univ S
      have hlt : S.card < Fintype.card V := by
        rcases hle.lt_or_eq with h1 | h1
        · exact h1
        · exact absurd ((card_eq_iff_eq_univ S).1 h1) hu
      have hSe := hS.even
      have hl : l ∈ S := hB (mem_ball.2 (Or.inl rfl))
      have hl0 : (out G S l).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro w hw
        rw [mem_out] at hw
        exact hw.1 (hB (mem_ball.2 (Or.inr hw.2)))
      -- double counting
      have hdc : ∑ s ∈ S, (out G S s).card = ∑ u ∈ Sᶜ, (S.filter (fun w => G.Adj u w)).card := by
        have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := Sᶜ)
          (fun a b => G.Adj a b)
        simp only [bipartiteAbove, bipartiteBelow] at this
        convert this using 2 with x hx x hx
        · congr 1; ext w; simp [out]
        · congr 1; ext w; simp [G.adj_comm]
      have hup : ∑ s ∈ S, (out G S s).card + 1 ≤ S.card := by
        rw [← insert_erase hl, sum_insert (notMem_erase _ _), insert_erase hl, hl0]
        have : ∑ s ∈ S.erase l, (out G S s).card ≤ ∑ s ∈ S.erase l, 1 :=
          sum_le_sum (fun s hs => by have := hex s (mem_of_mem_erase hs); omega)
        rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hl] at this
        have : 0 < S.card := card_pos.2 ⟨l, hl⟩
        omega
      obtain ⟨r, hr⟩ : ∃ r, r = Fintype.card V - S.card := ⟨_, rfl⟩
      obtain ⟨t, ht⟩ : ∃ t, S.card = G.degree l + 3 + t := ⟨S.card - (G.degree l + 3), by omega⟩
      have hlow : ∀ u ∈ Sᶜ, t + 2 ≤ (S.filter (fun w => G.Adj u w)).card := by
        intro u hu'
        have hu'' : u ∉ S := by simpa using hu'
        have h1 := h.deg (fun hh => hu'' (hB hh))
        have h2 := degree_le_out (G := G) S u
        have h3 : (out G S u).card + 1 ≤ r := by
          have h4 : out G S u ⊆ Sᶜ.erase u := by
            intro w hw
            rw [mem_out] at hw
            simp [hw.1, hw.2.ne']
          have h5 := card_le_card h4
          rw [card_erase_of_mem hu', card_compl] at h5
          omega
        omega
      have hsum : r * (t + 2) ≤ ∑ u ∈ Sᶜ, (S.filter (fun w => G.Adj u w)).card := by
        have := card_nsmul_le_sum Sᶜ _ _ hlow
        rwa [card_compl, ← hr, smul_eq_mul] at this
      obtain ⟨i, hi⟩ := h.even
      obtain ⟨j, hj⟩ := hSe
      have hr2 : 2 ≤ r := by omega
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
      have h6 : (r' + 2) * (t + 2) = r' * t + 2 * r' + 2 * t + 4 := by ring
      have h7 := h.small
      have h8 : 0 ≤ r' * t := Nat.zero_le _
      omega

/-! ### Seeds -/

theorem Setup.seed {l : V} (h : Setup G l) {S : Finset V} (hS : OddT G S) (hB : ball G l ⊆ S)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hx' : x ∉ ball G l) (hy' : y ∉ ball G l) (hxy : x ≠ y) :
    HasOST G := by
  refine h.extend _ S rfl hS hB ?_
  have h1 : insert x (insert y (ball G l)) ⊆ S := by
    intro z hz
    simp only [mem_insert] at hz
    rcases hz with rfl | rfl | hz
    exacts [hx, hy, hB hz]
  have h2 := card_le_card h1
  rw [card_insert_of_notMem (by simp [hxy, hx']), card_insert_of_notMem hy', card_ball] at h2
  omega

theorem exists_ne_of_card {A : Finset V} (h : 2 ≤ A.card) (x : V) : ∃ y ∈ A, y ≠ x := by
  obtain ⟨y, hy⟩ := card_pos.1 (show 0 < (A.erase x).card from by
    have := pred_card_le_card_erase (s := A) (a := x); omega)
  exact ⟨y, mem_of_mem_erase hy, ne_of_mem_erase hy⟩

theorem exists_ne₃_of_card {A : Finset V} (h : 4 ≤ A.card) (x y z : V) :
    ∃ w ∈ A, w ≠ x ∧ w ≠ y ∧ w ≠ z := by
  have h1 := pred_card_le_card_erase (s := A) (a := x)
  have h2 := pred_card_le_card_erase (s := A.erase x) (a := y)
  have h3 := pred_card_le_card_erase (s := (A.erase x).erase y) (a := z)
  obtain ⟨w, hw⟩ := card_pos.1 (show 0 < (((A.erase x).erase y).erase z).card from by omega)
  simp only [mem_erase] at hw
  exact ⟨w, hw.2.2.2, hw.2.2.1, hw.2.1, hw.1⟩

/-- (2) of the text. -/
theorem Setup.two {l : V} (h : Setup G l) {q : V} (hq : q ∉ ball G l) :
    2 ≤ (out G (ball G l) q).card := by
  have h1 := h.deg hq
  have h2 := degree_le_out (G := G) (ball G l) q
  have h3 : ((ball G l).filter (fun w => G.Adj q w)).card ≤ G.degree l := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    apply card_le_card
    intro w hw
    rw [mem_filter, mem_ball] at hw
    rcases hw with ⟨rfl | h4, h5⟩
    · exact absurd (mem_ball.2 (Or.inr h5.symm)) hq
    · simpa using h4
  have := h.small
  omega

theorem Setup.exists_out {l : V} (h : Setup G l) : ∃ a, G.Adj l a ∧ (out G (ball G l) a).Nonempty := by
  by_contra hh
  push Not at hh
  have hst : ∀ x y, G.Adj x y → x ∈ ball G l → y ∈ ball G l := by
    intro x y hxy hx
    rw [mem_ball] at hx
    rcases hx with rfl | hx
    · exact mem_ball.2 (Or.inr hxy)
    · by_contra hy
      have := hh x hx
      exact (Finset.notMem_empty y) (this ▸ mem_out.2 ⟨hy, hxy⟩)
  have hall : ∀ x, x ∈ ball G l := by
    intro x
    obtain ⟨p⟩ := h.conn.preconnected l x
    have : ∀ {u v} (p : G.Walk u v), u ∈ ball G l → v ∈ ball G l := by
      intro u v p
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun hu => ih (hst _ _ h hu)
    exact this p (mem_ball.2 (Or.inl rfl))
  have h1 := card_ball (G := G) l
  have h2 : ball G l = univ := eq_univ_iff_forall.2 hall
  rw [h2, card_univ] at h1
  have := h.small
  omega

/-! ### Case A: odd degree -/

theorem caseA {l : V} (h : Setup G l) (hk : Odd (G.degree l)) : HasOST G ∨ HasEvenBridge G := by
  have hstar : OddT G ({l} ∪ G.neighborFinset l) :=
    OddT.star l _ (by rwa [SimpleGraph.card_neighborFinset_eq_degree]) (by simp)
  have hball : ({l} ∪ G.neighborFinset l) = ball G l := by ext; simp [ball]
  rw [hball] at hstar
  have hlB : l ∈ ball G l := mem_ball.2 (Or.inl rfl)
  have hcB := card_ball (G := G) l
  have hsm := h.small
  by_cases hA1 : ∃ a ∈ ball G l, 2 ≤ (out G (ball G l) a).card
  · -- A1
    left
    obtain ⟨a, ha, h2⟩ := hA1
    obtain ⟨L, hL, hL2⟩ := exists_subset_card_eq h2
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hL2
    have hL' : ∀ w ∈ ({x, y} : Finset V), w ∉ ball G l ∧ G.Adj a w := fun w hw => mem_out.1 (hL hw)
    exact h.seed (hstar.grow a ha _ (by rw [hL2]; exact even_two) hL') subset_union_left
      (by simp : x ∈ _) (by simp : y ∈ _) (hL' x (by simp)).1 (hL' y (by simp)).1 hxy
  push Not at hA1
  have huniq : ∀ a ∈ ball G l, ∀ x y, x ∉ ball G l → y ∉ ball G l → G.Adj a x → G.Adj a y →
      x = y := by
    intro a ha x y hx hy hax hay
    exact card_le_one.1 (by have := hA1 a ha; omega) x (mem_out.2 ⟨hx, hax⟩) y (mem_out.2 ⟨hy, hay⟩)
  -- N[l] is a clique
  have hclique : ∀ a ∈ ball G l, ∀ b ∈ ball G l, a ≠ b → G.Adj a b := by
    intro a ha b hb hab
    by_contra hn
    have hd : ∀ a ∈ ball G l, ∀ b ∈ ball G l, a ≠ b → ¬ G.Adj a b → G.degree a ≤ G.degree l := by
      intro a ha b hb hab hn
      have h1 := degree_le_out (G := G) (ball G l) a
      have h2 := hA1 a ha
      have h3 : (ball G l).filter (fun w => G.Adj a w) ⊆ ((ball G l).erase a).erase b := by
        intro w hw
        rw [mem_filter] at hw
        simp only [mem_erase]
        exact ⟨fun e => hn (e ▸ hw.2), hw.2.ne', hw.1⟩
      have h4 := card_le_card h3
      rw [card_erase_of_mem (by simp [hab.symm, hb]), card_erase_of_mem ha, hcB] at h4
      have : 0 < G.degree l := hk.pos
      omega
    have h1 := hd a ha b hb hab hn
    have h2 := hd b hb a ha hab.symm (fun e => hn e.symm)
    have h3 := h.ore a b hab hn
    omega
  obtain ⟨a₁, hla₁, q₁, hq₁⟩ := h.exists_out
  rw [mem_out] at hq₁
  have ha₁ : a₁ ∈ ball G l := mem_ball.2 (Or.inr hla₁)
  by_cases hA2 : ∀ a ∈ ball G l, (out G (ball G l) a).Nonempty → a = a₁
  · -- A2
    right
    refine evenBridge_of_cut h.conn h.even (ball G l) (by rw [hcB]; exact hk.add_one) a₁ q₁ ha₁
      hq₁.1 hq₁.2 ?_
    intro x hx y hy hxy
    have e := hA2 x hx ⟨y, mem_out.2 ⟨hy, hxy⟩⟩
    subst e
    exact ⟨rfl, huniq x hx y q₁ hy hq₁.1 hxy hq₁.2⟩
  left
  push Not at hA2
  obtain ⟨a₂', ha₂', ⟨q₂', hq₂'⟩, hne'⟩ := hA2
  rw [mem_out] at hq₂'
  by_cases hA3 : ∃ a₂ ∈ ball G l, ∃ q₂, q₂ ∉ ball G l ∧ G.Adj a₂ q₂ ∧ q₂ ≠ q₁
  · -- A3
    obtain ⟨a₂, ha₂, q₂, hq₂, haq₂, hqq⟩ := hA3
    have hne : a₁ ≠ a₂ := by
      rintro rfl; exact hqq (huniq a₁ ha₁ q₂ q₁ hq₂ hq₁.1 haq₂ hq₁.2)
    have hk3 : 4 ≤ (ball G l).card := by
      have : 2 ≤ (ball G l).card := by
        have : ({a₁, a₂} : Finset V) ⊆ ball G l := by
          intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
        have := card_le_card this
        rwa [card_pair hne] at this
      -- card = k+1 is even; exclude 2 : then l is one of a₁, a₂, which has no neighbour outside
      have hl1 : l ≠ a₁ := hla₁.ne
      have hl2 : l ≠ a₂ := by rintro rfl; exact hq₂ (mem_ball.2 (Or.inr haq₂))
      have h3 : ({l, a₁, a₂} : Finset V) ⊆ ball G l := by
        intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption
      have h4 := card_le_card h3
      rw [card_insert_of_notMem (by simp [hl1, hl2]), card_pair hne] at h4
      obtain ⟨i, hi⟩ := hk
      omega
    obtain ⟨c, hc, hc1, hc2, -⟩ := exists_ne₃_of_card hk3 a₁ a₂ a₂
    have hq1a : ∀ z ∈ ball G l, z ≠ q₁ := fun z hz e => hq₁.1 (e ▸ hz)
    have hq2a : ∀ z ∈ ball G l, z ≠ q₂ := fun z hz e => hq₂ (e ▸ hz)
    have t1 : OddT G ({a₁} ∪ {a₂, c, q₁}) := by
      refine OddT.star a₁ _ ?_ ?_
      · rw [card_insert_of_notMem (by simp [hc2.symm, hq1a a₂ ha₂]), card_pair (hq1a c hc)]
        decide
      · intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        exacts [hclique _ ha₁ _ ha₂ hne, hclique _ ha₁ _ hc hc1.symm, hq₁.2]
    have t2 := t1.grow a₂ (by simp) (insert q₂ (((ball G l).erase a₁).erase a₂ |>.erase c)) (by
      rw [card_insert_of_notMem (by simp [hq₂]), card_erase_of_mem (by simp [hc, hc1, hc2]),
        card_erase_of_mem (by simp [ha₂, hne.symm]), card_erase_of_mem ha₁, hcB]
      obtain ⟨i, hi⟩ := hk
      exact ⟨i - 0, by omega⟩) (by
      intro w hw
      simp only [mem_insert, mem_erase] at hw
      rcases hw with rfl | ⟨h1, h2, h3, h4⟩
      · exact ⟨by simp [(hq2a a₁ ha₁).symm, (hq2a a₂ ha₂).symm, (hq2a c hc).symm, hqq], haq₂⟩
      · exact ⟨by simp [h1, h2, h3, hq1a w h4], hclique _ ha₂ _ h4 h2.symm⟩)
    refine h.seed t2 ?_ (x := q₁) (y := q₂) (by simp) (by simp) hq₁.1 hq₂ hqq.symm
    intro z hz
    simp only [mem_union, mem_insert, mem_erase, mem_singleton]
    tauto
  · -- A4
    push Not at hA3
    have hq2 : q₂' = q₁ := hA3 a₂' ha₂' q₂' hq₂'.1 hq₂'.2
    subst hq2
    obtain ⟨p, hp⟩ := card_pos.1 (show 0 < (out G (ball G l) q₂').card from by have := h.two hq₁.1; omega)
    rw [mem_out] at hp
    have hqa : ∀ z ∈ ball G l, z ≠ q₂' := fun z hz e => hq₁.1 (e ▸ hz)
    have hpa : ∀ z ∈ ball G l, z ≠ p := fun z hz e => hp.1 (e ▸ hz)
    have t1 : OddT G ({q₂'} ∪ {a₁, a₂', p}) := by
      refine OddT.star q₂' _ ?_ ?_
      · rw [card_insert_of_notMem (by simp [hne'.symm, hpa a₁ ha₁]), card_pair (hpa a₂' ha₂')]
        decide
      · intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        exacts [hq₁.2.symm, hq₂'.2.symm, hp.2]
    have t2 := t1.grow a₁ (by simp) (((ball G l).erase a₁).erase a₂') (by
      rw [card_erase_of_mem (by simp [ha₂', hne']), card_erase_of_mem ha₁, hcB]
      obtain ⟨i, hi⟩ := hk
      exact ⟨i, by omega⟩) (by
      intro w hw
      simp only [mem_erase] at hw
      obtain ⟨h1, h2, h3⟩ := hw
      exact ⟨by simp [h1, h2, hqa w h3, hpa w h3], hclique _ ha₁ _ h3 h2.symm⟩)
    refine h.seed t2 ?_ (x := q₂') (y := p) (by simp) (by simp) hq₁.1 hp.1 hp.2.ne
    intro z hz
    simp only [mem_union, mem_insert, mem_erase, mem_singleton]
    tauto

/-! ### Case B: even degree -/

theorem caseB {l : V} (h : Setup G l) (hk : Even (G.degree l)) : HasOST G ∨ HasEvenBridge G := by
  have hlB : l ∈ ball G l := mem_ball.2 (Or.inl rfl)
  have hcB := card_ball (G := G) l
  have hsm := h.small
  have hten := h.ten
  have hnB : ∀ z ∈ ball G l, ∀ q, q ∉ ball G l → z ≠ q := fun z hz q hq e => hq (e ▸ hz)
  have hlq : ∀ q, q ∉ ball G l → l ≠ q := hnB l hlB
  have hnl : ∀ q, q ∉ ball G l → ¬ G.Adj l q := fun q hq e => hq (mem_ball.2 (Or.inr e))
  obtain ⟨a₀, hla₀, q₀, hq₀⟩ := h.exists_out
  rw [mem_out] at hq₀
  have hkpos : 0 < G.degree l := (G.degree_pos_iff_exists_adj l).2 ⟨a₀, hla₀⟩
  -- the star at `l` with one leaf removed
  have hstar : ∀ b, G.Adj l b → OddT G ({l} ∪ (G.neighborFinset l).erase b) := by
    intro b hb
    refine OddT.star l _ ?_ (by simp)
    rw [card_erase_of_mem (by simpa using hb), SimpleGraph.card_neighborFinset_eq_degree]
    obtain ⟨i, hi⟩ := hk
    exact ⟨i - 1, by omega⟩
  by_cases hB1 : ∃ a b q, G.Adj l a ∧ G.Adj l b ∧ G.Adj a b ∧ q ∉ ball G l ∧ G.Adj a q
  · -- B1
    left
    obtain ⟨a, b, q, ha, hb, hab, hq, haq⟩ := hB1
    have haB : a ∈ ball G l := mem_ball.2 (Or.inr ha)
    have hbB : b ∈ ball G l := mem_ball.2 (Or.inr hb)
    obtain ⟨L, hL, hL2⟩ := exists_subset_card_eq (h.two hq)
    obtain ⟨p, p', hpp, rfl⟩ := card_eq_two.1 hL2
    have hp := mem_out.1 (hL (by simp : p ∈ _))
    have hp' := mem_out.1 (hL (by simp : p' ∈ _))
    have t2 := (hstar b hb).grow a (by simp [ha, hab.ne]) {b, q}
      (by rw [card_pair (hnB b hbB q hq)]; exact even_two) (by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact ⟨by simp [hb.ne'], hab⟩
        · exact ⟨by simp [(hlq w hq).symm, hnl _ hq], haq⟩)
    have t3 := t2.grow q (by simp) {p, p'} (by rw [hL2]; exact even_two) (by
        intro w hw
        have hw' := mem_out.1 (hL hw)
        refine ⟨?_, hw'.2⟩
        simp [(hlq w hw'.1).symm, (hnB b hbB w hw'.1).symm, hw'.2.ne',
          hnl _ hw'.1])
    refine h.seed t3 ?_ (x := p) (y := p') (by simp) (by simp) hp.1 hp'.1 hpp
    intro z hz
    rw [mem_ball] at hz
    simp only [mem_union, mem_insert, mem_erase, mem_singleton, SimpleGraph.mem_neighborFinset]
    tauto
  push Not at hB1
  -- `out` of a vertex of X₁
  have hdeg : ∀ a, G.Adj l a → (out G (ball G l) a).Nonempty →
      G.degree a ≤ (out G (ball G l) a).card + 1 := by
    intro a ha ⟨q, hq⟩
    rw [mem_out] at hq
    have h1 := degree_le_out (G := G) (ball G l) a
    have h2 : (ball G l).filter (fun w => G.Adj a w) ⊆ {l} := by
      intro w hw
      rw [mem_filter, mem_ball] at hw
      rcases hw with ⟨rfl | h3, h4⟩
      · simp
      · exact absurd hq.2 (hB1 a w q ha h3 h4 hq.1)
    have h3 := card_le_card h2
    rw [card_singleton] at h3
    omega
  by_cases hB2 : ∀ a, G.Adj l a → (out G (ball G l) a).Nonempty → a = a₀
  · -- B2
    right
    have ha₀B : a₀ ∈ ball G l := mem_ball.2 (Or.inr hla₀)
    refine evenBridge_of_cut h.conn h.even ((ball G l).erase a₀)
      (by rw [card_erase_of_mem ha₀B, hcB]; simpa using hk) l a₀ (by simp [hlB, hla₀.ne])
      (by simp) hla₀ ?_
    intro x hx y hy hxy
    rw [mem_erase] at hx
    rcases mem_ball.1 hx.2 with rfl | hlx
    · refine ⟨rfl, ?_⟩
      by_contra hne
      exact hy (mem_erase.2 ⟨hne, mem_ball.2 (Or.inr hxy)⟩)
    · exfalso
      by_cases hy0 : y = a₀
      · subst hy0
        exact hB1 y x q₀ hla₀ hlx hxy.symm hq₀.1 hq₀.2
      · have hyB : y ∉ ball G l := fun hh => hy (mem_erase.2 ⟨hy0, hh⟩)
        exact hx.1 (hB2 x hlx ⟨y, mem_out.2 ⟨hyB, hxy⟩⟩)
  left
  push Not at hB2
  -- (3)
  have h3 : ∀ a b, a ≠ b → G.Adj l a → G.Adj l b → (out G (ball G l) a).Nonempty →
      (out G (ball G l) b).Nonempty →
      Fintype.card V ≤ (out G (ball G l) a).card + (out G (ball G l) b).card + 4 := by
    intro a b hab ha hb hoa hob
    have h1 := hdeg a ha hoa
    have h2 := hdeg b hb hob
    obtain ⟨q, hq⟩ := hoa
    rw [mem_out] at hq
    have h3 := h.ore a b hab (fun e => hB1 a b q ha hb e hq.1 hq.2)
    omega
  by_cases hB3 : ∃ a b q, a ≠ b ∧ G.Adj l a ∧ G.Adj l b ∧ q ∉ ball G l ∧ G.Adj a q ∧ G.Adj b q
  · -- B3
    have key : ∀ a b q, a ≠ b → G.Adj l a → G.Adj l b → q ∉ ball G l → G.Adj a q → G.Adj b q →
        2 ≤ (out G (ball G l) a).card → HasOST G := by
      intro a b q hab ha hb hq haq hbq h2
      have haB : a ∈ ball G l := mem_ball.2 (Or.inr ha)
      have hbB : b ∈ ball G l := mem_ball.2 (Or.inr hb)
      obtain ⟨q', hq', hqq⟩ := exists_ne_of_card h2 q
      obtain ⟨p, hp, hpq⟩ := exists_ne_of_card (h.two hq) q'
      rw [mem_out] at hq' hp
      have t2 := (hstar b hb).grow a (by simp [ha, hab]) {q, q'}
        (by rw [card_pair hqq.symm]; exact even_two) (by
          intro w hw
          simp only [mem_insert, mem_singleton] at hw
          have hw' : w ∉ ball G l ∧ G.Adj a w := by
            rcases hw with rfl | rfl
            exacts [⟨hq, haq⟩, hq']
          exact ⟨by simp [(hlq w hw'.1).symm, hnl _ hw'.1], hw'.2⟩)
      have t3 := t2.grow q (by simp) {b, p}
        (by rw [card_pair (hnB b hbB p hp.1)]; exact even_two) (by
          intro w hw
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact ⟨by simp [hb.ne', hnB w hbB q hq, hnB w hbB q' hq'.1], hbq.symm⟩
          · exact ⟨by simp [(hlq w hp.1).symm, hp.2.ne', hpq,
              hnl _ hp.1], hp.2⟩)
      refine h.seed t3 ?_ (x := q) (y := q') (by simp) (by simp) hq hq'.1 hqq.symm
      intro z hz
      rw [mem_ball] at hz
      simp only [mem_union, mem_insert, mem_erase, mem_singleton, SimpleGraph.mem_neighborFinset]
      tauto
    obtain ⟨a, b, q, hab, ha, hb, hq, haq, hbq⟩ := hB3
    have h4 := h3 a b hab ha hb ⟨q, mem_out.2 ⟨hq, haq⟩⟩ ⟨q, mem_out.2 ⟨hq, hbq⟩⟩
    by_cases h5 : 2 ≤ (out G (ball G l) a).card
    · exact key a b q hab ha hb hq haq hbq h5
    · exact key b a q hab.symm hb ha hq hbq haq (by omega)
  · -- B4
    push Not at hB3
    obtain ⟨a₁, hla₁, hoa₁, hne⟩ := hB2
    have hoa₀ : (out G (ball G l) a₀).Nonempty := ⟨q₀, mem_out.2 hq₀⟩
    have hdis : Disjoint (out G (ball G l) a₀) (out G (ball G l) a₁) := by
      rw [disjoint_left]
      intro q h1 h2
      rw [mem_out] at h1 h2
      exact hB3 a₀ a₁ q hne.symm hla₀ hla₁ h1.1 h1.2 h2.2
    have hU : (out G (ball G l) a₀).card + (out G (ball G l) a₁).card ≤
        Fintype.card V - (G.degree l + 1) := by
      rw [← card_union_of_disjoint hdis, ← hcB, ← card_compl]
      apply card_le_card
      intro q hq
      simp only [mem_union, mem_out] at hq
      simp only [mem_compl]
      tauto
    have h4 := h3 a₀ a₁ hne.symm hla₀ hla₁ hoa₀ hoa₁
    have hk2 : G.degree l = 2 := by
      have : 2 ≤ G.degree l := by obtain ⟨i, hi⟩ := hk; omega
      have : G.degree l ≤ 3 := by omega
      obtain ⟨i, hi⟩ := hk; omega
    -- every vertex of Q has at most one neighbour in N[l]
    have hbig : ∀ q, q ∉ ball G l → Fintype.card V ≤ (out G (ball G l) q).card + 5 := by
      intro q hq
      have h5 := h.deg hq
      have h6 := degree_le_out (G := G) (ball G l) q
      have h7 : ((ball G l).filter (fun w => G.Adj q w)).card ≤ 1 := by
        rw [card_le_one]
        intro x hx y hy
        rw [mem_filter, mem_ball] at hx hy
        have hx' : G.Adj l x := by
          rcases hx.1 with rfl | e
          · exact absurd (mem_ball.2 (Or.inr hx.2.symm)) hq
          · exact e
        have hy' : G.Adj l y := by
          rcases hy.1 with rfl | e
          · exact absurd (mem_ball.2 (Or.inr hy.2.symm)) hq
          · exact e
        by_contra hxy
        exact hB3 x y q hxy hx' hy' hq hx.2.symm hy.2.symm
      omega
    have key : ∀ a b, a ≠ b → G.Adj l a → G.Adj l b → 3 ≤ (out G (ball G l) a).card →
        (out G (ball G l) b).Nonempty → HasOST G := by
      intro a b hab ha hb h5 ⟨s, hs⟩
      rw [mem_out] at hs
      have haB : a ∈ ball G l := mem_ball.2 (Or.inr ha)
      have hbB : b ∈ ball G l := mem_ball.2 (Or.inr hb)
      have hballeq : ball G l = {l, a, b} := by
        symm; apply eq_of_subset_of_card_le
        · intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption
        · rw [hcB, hk2, card_insert_of_notMem (by simp [ha.ne, hb.ne]), card_pair hab]
      have has : ¬ G.Adj a s := fun e => hB3 a b s hab ha hb hs.1 e hs.2
      -- a neighbour `q` of `a` adjacent to `s`
      obtain ⟨q, hq, hsq⟩ : ∃ q ∈ out G (ball G l) a, G.Adj s q := by
        by_contra hh
        push Not at hh
        have h6 : out G (ball G l) s ⊆ (((ball G l)ᶜ.erase s) \ out G (ball G l) a) := by
          intro w hw
          have hw' := mem_out.1 hw
          simp only [mem_sdiff, mem_erase, mem_compl]
          exact ⟨⟨hw'.2.ne', hw'.1⟩, fun e => hh w e hw'.2⟩
        have h7 := card_le_card h6
        rw [card_sdiff_of_subset, card_erase_of_mem (by simpa using hs.1), card_compl, hcB, hk2] at h7
        · have := hbig s hs.1
          omega
        · intro w hw
          rw [mem_out] at hw
          simp only [mem_erase, mem_compl]
          exact ⟨fun e => has (e ▸ hw.2), hw.1⟩
      obtain ⟨q', hq', hqq⟩ := exists_ne_of_card (by omega : 2 ≤ (out G (ball G l) a).card) q
      rw [mem_out] at hq hq'
      have hsq' : s ≠ q' := fun e => has (e ▸ hq'.2)
      obtain ⟨p, hp, hps, hpq', -⟩ := exists_ne₃_of_card
        (by have := hbig q hq.1; omega : 4 ≤ (out G (ball G l) q).card) s q' q'
      obtain ⟨p', hp', hp'q, hp'q', hp'p⟩ := exists_ne₃_of_card
        (by have := hbig s hs.1; omega : 4 ≤ (out G (ball G l) s).card) q q' p
      rw [mem_out] at hp hp'
      have t1 : OddT G ({a} ∪ {l, q, q'}) := by
        refine OddT.star a _ ?_ ?_
        · rw [card_insert_of_notMem (by simp [hlq q hq.1, hlq q' hq'.1]), card_pair hqq.symm]
          decide
        · intro w hw
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          exacts [ha.symm, hq.2, hq'.2]
      have t2 := t1.grow q (by simp) {s, p} (by rw [card_pair hps.symm]; exact even_two) (by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact ⟨by simp [(hnB a haB w hs.1).symm, (hlq w hs.1).symm, hsq.ne, hsq'], hsq.symm⟩
        · exact ⟨by simp [(hnB a haB w hp.1).symm, (hlq w hp.1).symm, hp.2.ne', hpq'], hp.2⟩)
      have t3 := t2.grow s (by simp) {b, p'}
        (by rw [card_pair (hnB b hbB p' hp'.1)]; exact even_two) (by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact ⟨by simp [hab.symm, hb.ne', hnB w hbB q hq.1, hnB w hbB q' hq'.1,
            hnB w hbB s hs.1, hnB w hbB p hp.1], hs.2.symm⟩
        · exact ⟨by simp [(hnB a haB w hp'.1).symm, (hlq w hp'.1).symm, hp'q, hp'q', hp'p,
            hp'.2.ne'], hp'.2⟩)
      refine h.seed t3 ?_ (x := q) (y := q') (by simp) (by simp) hq.1 hq'.1 hqq.symm
      rw [hballeq]
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      simp only [mem_union, mem_insert, mem_singleton]
      rcases hz with rfl | rfl | rfl <;> simp
    by_cases h5 : 3 ≤ (out G (ball G l) a₀).card
    · exact key a₀ a₁ hne.symm hla₀ hla₁ h5 hoa₁
    · exact key a₁ a₀ hne hla₁ hla₀ (by omega) hoa₀

/-- **Theorem B.** A connected graph of even order `n ≥ 10` with `d(u)+d(v) ≥ n-2` for all distinct
nonadjacent `u, v` and with a vertex of degree at most `n/2-2` has an odd spanning tree or a bridge
whose removal leaves two components of even order. -/
theorem theoremB (hconn : G.Connected) (heven : Even (Fintype.card V)) (hten : 10 ≤ Fintype.card V)
    (hore : ∀ u v, u ≠ v → ¬ G.Adj u v → Fintype.card V - 2 ≤ G.degree u + G.degree v)
    (hsmall : ∃ l, G.degree l ≤ Fintype.card V / 2 - 2) :
    HasOST G ∨ HasEvenBridge G := by
  obtain ⟨l, hl⟩ := hsmall
  have h : Setup G l :=
    ⟨hconn, heven, hten, fun u v h1 h2 => by have := hore u v h1 h2; omega, by omega⟩
  rcases Nat.even_or_odd (G.degree l) with hk | hk
  · exact caseB h hk
  · exact caseA h hk

end OddTrees

#print axioms OddTrees.theoremB
