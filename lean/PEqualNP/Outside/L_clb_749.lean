import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_749_aux

private def Step (b x y : Prop) : Prop := (b ∧ x ∧ y) ∨ (¬b ∧ (x ∨ y))

private def Realizes {n : ℕ} (d : ℕ) (f : Finset (Fin n) → Prop) : Prop :=
  ∃ (op : ℕ → ℕ → Prop) (leaf : ℕ → Fin n),
    ∀ (S : Finset (Fin n)) (v : ℕ → ℕ → Prop),
      (∀ k j : ℕ, k < d → j < 2 ^ k →
        (v k j ↔ Step (op k j) (v (k + 1) (2 * j)) (v (k + 1) (2 * j + 1)))) →
      (∀ j : ℕ, j < 2 ^ d → (v d j ↔ leaf j ∈ S)) → (v 0 0 ↔ f S)

private theorem realize_congr {n d : ℕ} {f g : Finset (Fin n) → Prop}
    (h : Realizes d f) (eq : ∀ S, f S ↔ g S) : Realizes d g := by
  obtain ⟨op, leaf, h⟩ := h
  exact ⟨op, leaf, fun S v hv hl => (h S v hv hl).trans (eq S)⟩

private theorem realize_leaf {n : ℕ} (i : Fin n) : Realizes 0 (fun S => i ∈ S) :=
  ⟨fun _ _ => False, fun _ => i, fun _ _ _ hl => hl 0 (by decide)⟩

private theorem realize_join {n d : ℕ} {f g : Finset (Fin n) → Prop}
    (hf : Realizes d f) (hg : Realizes d g) (b : Prop) :
    Realizes (d + 1) (fun S => Step b (f S) (g S)) := by
  obtain ⟨opA, leafA, hA⟩ := hf
  obtain ⟨opB, leafB, hB⟩ := hg
  classical
  let op : ℕ → ℕ → Prop := fun k j => match k with
    | 0 => b
    | k + 1 => if j < 2 ^ k then opA k j else opB k (j - 2 ^ k)
  let leaf : ℕ → Fin n := fun j => if j < 2 ^ d then leafA j else leafB (j - 2 ^ d)
  refine ⟨op, leaf, ?_⟩
  intro S v hv hl
  have hh (k : ℕ) : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
  have left : v 1 0 ↔ f S := hA S (fun k j => v (k + 1) j) (by
    intro k j hk hj
    have hij : j < (2 : ℕ) ^ (k + 1) := by rw [hh]; omega
    simpa only [op, ite_eq_left hj, Nat.add_assoc] using hv (k + 1) j (by omega) hij) (by
    intro j hj
    have hij : j < (2 : ℕ) ^ (d + 1) := by rw [hh]; omega
    simpa only [leaf, ite_eq_left hj] using hl j hij)
  have right : v 1 1 ↔ g S := hB S (fun k j => v (k + 1) (2 ^ k + j)) (by
    intro k j hk hj
    have hij : 2 ^ k + j < (2 : ℕ) ^ (k + 1) := by rw [hh]; omega
    have hh0 : 2 * ((2 : ℕ) ^ k + j) = 2 ^ (k + 1) + 2 * j := by rw [hh]; omega
    have hh1 : 2 * ((2 : ℕ) ^ k + j) + 1 = 2 ^ (k + 1) + (2 * j + 1) := by rw [hh]; omega
    have hd : ¬ (2 : ℕ) ^ k + j < 2 ^ k := by omega
    simpa only [op, ite_eq_right hd, Nat.add_sub_cancel_left, hh0, hh1, Nat.add_assoc] using
      hv (k + 1) (2 ^ k + j) (by omega) hij) (by
    intro j hj
    have hij : 2 ^ d + j < (2 : ℕ) ^ (d + 1) := by rw [hh]; omega
    have hd : ¬ (2 : ℕ) ^ d + j < 2 ^ d := by omega
    simpa only [leaf, ite_eq_right hd, Nat.add_sub_cancel_left] using hl (2 ^ d + j) hij)
  have root := hv 0 0 (by omega) (by norm_num)
  simpa only [op, Nat.mul_zero, Nat.zero_add, left, right] using root

private theorem realize_and {n d : ℕ} {f g : Finset (Fin n) → Prop}
    (hf : Realizes d f) (hg : Realizes d g) : Realizes (d + 1) (fun S => f S ∧ g S) :=
  realize_congr (realize_join hf hg True) (fun _ => by simp [Step])

private theorem realize_or {n d : ℕ} {f g : Finset (Fin n) → Prop}
    (hf : Realizes d f) (hg : Realizes d g) : Realizes (d + 1) (fun S => f S ∨ g S) :=
  realize_congr (realize_join hf hg False) (fun _ => by simp [Step])

private theorem realize_succ {n d : ℕ} {f : Finset (Fin n) → Prop}
    (h : Realizes d f) : Realizes (d + 1) f :=
  realize_congr (realize_or h h) (fun _ => or_self_iff)

private theorem split_bound {α : Type} [DecidableEq α] (A : Finset α) (m : ℕ)
    (hm : m < A.card) (h : A.card ≤ 2 * m) :
    ∃ B ⊆ A, B.card = m ∧ (A \ B).card ≤ m := by
  obtain ⟨B, hB, hcard⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hm)
  exact ⟨B, hB, hcard, by rw [Finset.card_sdiff_of_subset hB, hcard]; omega⟩

private theorem realize_disj {α : Type} [DecidableEq α] {n d : ℕ}
    (f : α → Finset (Fin n) → Prop) (k : ℕ) (A : Finset α)
    (hn : A.Nonempty) (hc : A.card ≤ 2 ^ k) (hr : ∀ a ∈ A, Realizes d (f a)) :
    Realizes (d + k) (fun S => ∃ a ∈ A, f a S) := by
  induction k generalizing A with
  | zero =>
    obtain ⟨a,ha⟩ := hn
    have hs : A = {a} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr ha)
      (by simpa using hc)).symm
    subst A
    have ht : Realizes d (fun S => ∃ j ∈ ({a} : Finset α), f j S) :=
      realize_congr (hr a (by simp)) (fun _ => by simp)
    simpa using ht
  | succ k ih =>
    by_cases hb : A.card ≤ 2 ^ k
    · simpa only [Nat.add_succ] using realize_succ (ih A hn hb hr)
    · have hh : A.card ≤ 2 * 2 ^ k := by simpa [pow_succ, Nat.mul_comm] using hc
      obtain ⟨B,hB,hcard,hrest⟩ := split_bound A (2 ^ k) (by omega) hh
      have hBne : B.Nonempty := Finset.card_pos.mp (by rw [hcard]; positivity)
      have hrestne : (A \ B).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset hB, hcard]; omega)
      have h₁ := ih B hBne (by omega) (fun x hx => hr x (hB hx))
      have h₂ := ih (A \ B) hrestne hrest (fun x hx => hr x (Finset.mem_sdiff.mp hx).1)
      have hresult := realize_congr (realize_or h₁ h₂) (g := fun S => ∃ a ∈ A, f a S) (by
        intro S
        constructor
        · rintro (⟨a,ha,h⟩ | ⟨a,ha,h⟩)
          · exact ⟨a,hB ha,h⟩
          · exact ⟨a,(Finset.mem_sdiff.mp ha).1,h⟩
        · rintro ⟨a,ha,h⟩
          by_cases hmem : a ∈ B
          · exact Or.inl ⟨a,hmem,h⟩
          · exact Or.inr ⟨a,Finset.mem_sdiff.mpr ⟨ha,hmem⟩,h⟩)
      simpa only [Nat.add_succ] using hresult

private theorem realize_heap {n D : ℕ} {f : Finset (Fin n) → Prop} (h : Realizes D f) :
    ∃ (op : ℕ → Prop) (lit : ℕ → Fin n),
      ∀ val : Finset (Fin n) → ℕ → Prop,
        (∀ S : Finset (Fin n), ∀ j : ℕ, 1 ≤ j → j < 2 ^ D →
          (val S j ↔ ((op j ∧ val S (2 * j) ∧ val S (2 * j + 1)) ∨
            (¬ op j ∧ (val S (2 * j) ∨ val S (2 * j + 1)))))) →
        (∀ S : Finset (Fin n), ∀ j : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) → (val S j ↔ lit j ∈ S)) →
        ∀ S, (val S 1 ↔ f S) := by
  obtain ⟨gate, leaf, he⟩ := h
  let op : ℕ → Prop := fun j => gate j.log2 (j - 2 ^ j.log2)
  let lit : ℕ → Fin n := fun j => leaf (j - 2 ^ D)
  refine ⟨op, lit, ?_⟩
  intro val hv hl S
  have hp (d : ℕ) : (2 : ℕ) ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, Nat.mul_comm]
  have index (k j : ℕ) (hj : j < 2 ^ k) : (2 ^ k + j).log2 = k := by
    have hn : 2 ^ k + j ≠ 0 := by positivity
    apply (Nat.log2_eq_iff hn).2
    rw [hp]
    omega
  have res := he S (fun k j => val S (2 ^ k + j)) (by
    intro k j hk hj
    have ht : 2 ^ k + j < (2 : ℕ) ^ D := by
      have hkp : (2 : ℕ) ^ (k + 1) ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) (by omega)
      rw [hp] at hkp
      omega
    have h₁ : 2 * ((2 : ℕ) ^ k + j) = 2 ^ (k + 1) + 2 * j := by rw [hp]; omega
    have h₂ : 2 * ((2 : ℕ) ^ k + j) + 1 = 2 ^ (k + 1) + (2 * j + 1) := by rw [hp]; omega
    have hh : 1 ≤ 2 ^ k + j := by
      have : 0 < (2 : ℕ) ^ k := by positivity
      omega
    simpa only [op, Step, index k j hj, Nat.add_sub_cancel_left, h₁, h₂, Nat.add_assoc] using hv S (2 ^ k + j) hh ht) (by
    intro j hj
    have h₁ : (2 : ℕ) ^ D ≤ 2 ^ D + j := by omega
    have h₂ : 2 ^ D + j < (2 : ℕ) ^ (D + 1) := by rw [hp]; omega
    simpa only [lit, Nat.add_sub_cancel_left] using hl S (2 ^ D + j) h₁ h₂)
  exact res


private def Stat {n : ℕ} (lab : Fin n → ℕ) (P : ℕ) (A : Finset (Fin n))
    (c r : ℕ) (S : Finset (Fin n)) : Prop :=
  ∃ s : Finset (Fin n), s ⊆ A ∧ s ⊆ S ∧ s.card = c ∧ (∑ i ∈ s, lab i) % P = r

private theorem stat_zero {n P r : ℕ} {lab : Fin n → ℕ} {A : Finset (Fin n)}
    (h : Stat lab P A 0 r Finset.univ) (S : Finset (Fin n)) : Stat lab P A 0 r S := by
  obtain ⟨s, ha, _, hc, hr⟩ := h
  have he : s = ∅ := Finset.card_eq_zero.mp hc
  subst s
  exact ⟨∅, ha, Finset.empty_subset _, hc, hr⟩

private theorem stat_single {n P c r : ℕ} {lab : Fin n → ℕ} {A : Finset (Fin n)}
    (hA : A.card ≤ 1) (hc : 0 < c) (w : Stat lab P A c r Finset.univ) :
    ∃ i : Fin n, ∀ S : Finset (Fin n), i ∈ S ↔ Stat lab P A c r S := by
  obtain ⟨s, hsa, _, hsc, hsr⟩ := w
  have hcard := Finset.card_le_card hsa
  have h1 : s.card = 1 := by omega
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
  refine ⟨i, ?_⟩
  intro S
  constructor
  · intro hi
    exact ⟨{i},hsa,Finset.singleton_subset_iff.mpr hi,hsc,hsr⟩
  · rintro ⟨t, hta, htS, htc, _⟩
    have he₁ : ({i} : Finset (Fin n)) = A := Finset.eq_of_subset_of_card_le hsa (by simpa using hA)
    have he₂ : t = A := Finset.eq_of_subset_of_card_le hta (by omega)
    apply htS
    rw [he₂, ← he₁]
    simp

private abbrev Splits (c P : ℕ) := Fin (c + 1) × Fin P × Fin P

private noncomputable def feasible {n : ℕ} (lab : Fin n → ℕ) (P : ℕ)
    (A B : Finset (Fin n)) (c r : ℕ) : Finset (Splits c P) := by
  classical
  exact Finset.univ.filter (fun t => (t.2.1.val + t.2.2.val) % P = r ∧
    Stat lab P A t.1.val t.2.1.val Finset.univ ∧
    Stat lab P B (c - t.1.val) t.2.2.val Finset.univ)

private theorem feasible_mem {n P c r : ℕ} {lab : Fin n → ℕ} {A B : Finset (Fin n)}
    {t : Splits c P} : t ∈ feasible lab P A B c r ↔
      (t.2.1.val + t.2.2.val) % P = r ∧ Stat lab P A t.1.val t.2.1.val Finset.univ ∧
      Stat lab P B (c - t.1.val) t.2.2.val Finset.univ := by
  classical
  simp [feasible]

private theorem feasible_card {n P c r : ℕ} (lab : Fin n → ℕ) (A B : Finset (Fin n)) :
    (feasible lab P A B c r).card ≤ (c + 1) * P := by
  have hinj : Set.InjOn (fun t : Splits c P => (t.1, t.2.1)) ↑(feasible lab P A B c r) := by
    intro x hx y hy he
    have ex : x.1 = y.1 := congrArg (fun p : Fin (c + 1) × Fin P => p.1) he
    have ey : x.2.1 = y.2.1 := congrArg (fun p : Fin (c + 1) × Fin P => p.2) he
    have mx := (feasible_mem.mp hx).1
    have my := (feasible_mem.mp hy).1
    rw [ey] at mx
    have hmod : y.2.1.val + x.2.2.val ≡ y.2.1.val + y.2.2.val [MOD P] := mx.trans my.symm
    have hz := Nat.ModEq.add_left_cancel' y.2.1.val hmod
    change x.2.2.val % P = y.2.2.val % P at hz
    rw [Nat.mod_eq_of_lt x.2.2.isLt, Nat.mod_eq_of_lt y.2.2.isLt] at hz
    exact Prod.ext ex (Prod.ext ey (Fin.ext hz))
  have hh := Finset.card_le_card_of_injOn (fun t : Splits c P => (t.1, t.2.1))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _) hinj
  simpa using hh

private def Both {n P c : ℕ} (lab : Fin n → ℕ) (A B : Finset (Fin n))
    (t : Splits c P) (S : Finset (Fin n)) : Prop :=
  Stat lab P A t.1.val t.2.1.val S ∧ Stat lab P B (c - t.1.val) t.2.2.val S

private theorem stat_split {n P c r : ℕ} {lab : Fin n → ℕ} {T A : Finset (Fin n)}
    (hP : 0 < P) (hA : A ⊆ T) (S : Finset (Fin n)) :
    Stat lab P T c r S ↔ ∃ t ∈ feasible lab P A (T \ A) c r, Both lab A (T \ A) t S := by
  classical
  constructor
  · rintro ⟨s,hsT,hsS,hcard,hsum⟩
    let x := s ∩ A
    let y := s \ A
    have xd : x ⊆ A := Finset.inter_subset_right
    have yd : y ⊆ T \ A := Finset.sdiff_subset_sdiff hsT (by rfl)
    have xs : x ⊆ S := Finset.inter_subset_left.trans hsS
    have ys : y ⊆ S := Finset.sdiff_subset.trans hsS
    have dis : Disjoint x y := by
      apply Finset.disjoint_left.mpr
      intro i hix hiy
      exact (Finset.mem_sdiff.mp hiy).2 (Finset.mem_inter.mp hix).2
    have hu : x ∪ y = s := by
      ext i
      simp [x, y]
    have cc := Finset.card_union_of_disjoint dis
    rw [hu,hcard] at cc
    have ss := Finset.sum_union (f := lab) dis
    rw [hu] at ss
    let t : Splits c P :=
      (⟨x.card, by omega⟩, ⟨(∑ i ∈ x, lab i) % P, Nat.mod_lt _ hP⟩,
        ⟨(∑ i ∈ y, lab i) % P, Nat.mod_lt _ hP⟩)
    have xval : (t.2.1.val + t.2.2.val) % P = r := by
      change ((∑ i ∈ x, lab i) % P + (∑ i ∈ y, lab i) % P) % P = r
      rw [← Nat.add_mod, ← ss, hsum]
    have ycard : y.card = c - t.1.val := by change y.card = c - x.card; omega
    refine ⟨t, feasible_mem.mpr ⟨xval, ⟨x,xd,Finset.subset_univ _,rfl,rfl⟩,
      ⟨y,yd,Finset.subset_univ _,ycard,rfl⟩⟩,
      ⟨x,xd,xs,rfl,rfl⟩, ⟨y,yd,ys,ycard,rfl⟩⟩
  · rintro ⟨t,hm,⟨x,xa,xs,xc,xr⟩,⟨y,yb,ys,yc,yr⟩⟩
    have dis : Disjoint x y := by
      apply Finset.disjoint_left.mpr
      intro i hix hiy
      exact (Finset.mem_sdiff.mp (yb hiy)).2 (xa hix)
    have tc := t.1.isLt
    refine ⟨x ∪ y,Finset.union_subset (xa.trans hA) (yb.trans Finset.sdiff_subset),
      Finset.union_subset xs ys,?_,?_⟩
    · rw [Finset.card_union_of_disjoint dis,xc,yc]
      omega
    · rw [Finset.sum_union dis, Nat.add_mod, xr,yr]
      exact (feasible_mem.mp hm).1


private theorem build {n P : ℕ} (lab : Fin n → ℕ) (hP : 0 < P) (l : ℕ)
    (k : ℕ) (T : Finset (Fin n)) (hT : T.card ≤ 2 ^ k)
    (c r : ℕ) (hc : 0 < c) (hcl : c ≤ l) (hw : Stat lab P T c r Finset.univ) :
    Realizes (k * (Nat.clog 2 (l + 1) + Nat.clog 2 P + 1)) (Stat lab P T c r) := by
  classical
  let q := Nat.clog 2 (l + 1) + Nat.clog 2 P
  induction k generalizing T c r with
  | zero =>
    obtain ⟨i,he⟩ := stat_single (by simpa using hT) hc hw
    simpa using realize_congr (realize_leaf i) he
  | succ k ih =>
    obtain ⟨A,hA,ha,hb⟩ : ∃ A ⊆ T, A.card ≤ 2 ^ k ∧ (T \ A).card ≤ 2 ^ k := by
      by_cases hs : T.card ≤ 2 ^ k
      · exact ⟨T, by rfl, hs, by simp⟩
      · have ht : T.card ≤ 2 * 2 ^ k := by simpa [pow_succ, Nat.mul_comm] using hT
        obtain ⟨A,hA,ha,hb⟩ := split_bound T (2 ^ k) (by omega) ht
        exact ⟨A,hA,ha.le,hb⟩
    let B := T \ A
    let F := feasible lab P A B c r
    have hdec (S : Finset (Fin n)) : Stat lab P T c r S ↔ ∃ t ∈ F, Both lab A B t S :=
      stat_split hP hA S
    obtain ⟨t,ht,_⟩ := (hdec Finset.univ).mp hw
    have hn : F.Nonempty := ⟨t,ht⟩
    have hcount : F.card ≤ 2 ^ q := by
      calc
        F.card ≤ (c + 1) * P := feasible_card lab A B
        _ ≤ (l + 1) * P := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (2 ^ Nat.clog 2 (l + 1)) * (2 ^ Nat.clog 2 P) :=
          Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)
        _ = 2 ^ q := (pow_add 2 _ _).symm
    have hterms (i : Splits c P) (hi : i ∈ F) :
        Realizes (k * (q + 1) + 1) (Both lab A B i) := by
      obtain ⟨_, hwa, hwb⟩ := feasible_mem.mp hi
      have hi' := i.1.isLt
      by_cases hz : i.1.val = 0
      · have hr := ih B hb (c - i.1.val) i.2.2.val (by omega) (by omega) hwb
        exact realize_congr (realize_succ hr) (fun S => by
          have ht : Stat lab P A i.1.val i.2.1.val S := by
            rw [hz]
            exact stat_zero (by simpa only [hz] using hwa) S
          exact ⟨fun h => ⟨ht,h⟩, And.right⟩)
      · by_cases hz' : c - i.1.val = 0
        · have hr := ih A ha i.1.val i.2.1.val (by omega) (by omega) hwa
          exact realize_congr (realize_succ hr) (fun S => by
            have ht : Stat lab P B (c - i.1.val) i.2.2.val S := by
              rw [hz']
              exact stat_zero (by simpa only [hz'] using hwb) S
            exact ⟨fun h => ⟨h,ht⟩, And.left⟩)
        · exact realize_and (ih A ha i.1.val i.2.1.val (by omega) (by omega) hwa)
            (ih B hb (c - i.1.val) i.2.2.val (by omega) (by omega) hwb)
    have hh := realize_congr (realize_disj (Both lab A B) q F hn hcount hterms)
      (fun S => (hdec S).symm)
    have ee : (k + 1) * (q + 1) = k * (q + 1) + 1 + q := by ring
    change Realizes ((k + 1) * (q + 1)) (Stat lab P T c r)
    rwa [ee]

end PEqualNP.Outside.L_clb_749_aux

theorem PEqualNP.Outside.L_clb_749 : (
  ∀ (n l P : ℕ) (lab : Fin n → ℕ), 1 ≤ l → 1 ≤ P →
    (∃ s : Finset (Fin n), s.card = l ∧ (∑ i ∈ s, lab i) % P = 0) →
    ∃ (D : ℕ) (op : ℕ → Prop) (lit : ℕ → Fin n),
      D ≤ Nat.clog 2 n * (Nat.clog 2 (l + 1) + Nat.clog 2 P + 1) ∧
      ∀ val : Finset (Fin n) → ℕ → Prop,
        (∀ S : Finset (Fin n), ∀ j : ℕ, 1 ≤ j → j < 2 ^ D →
          (val S j ↔ ((op j ∧ val S (2 * j) ∧ val S (2 * j + 1)) ∨
            (¬ op j ∧ (val S (2 * j) ∨ val S (2 * j + 1)))))) →
        (∀ S : Finset (Fin n), ∀ j : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) → (val S j ↔ lit j ∈ S)) →
        ∀ S : Finset (Fin n),
          (val S 1 ↔ ∃ s : Finset (Fin n), s ⊆ S ∧ s.card = l ∧ (∑ i ∈ s, lab i) % P = 0)
  ) := by
  intro n l P lab hl hP hW
  open PEqualNP.Outside.L_clb_749_aux in
  have h : Stat lab P Finset.univ l 0 Finset.univ := by
    obtain ⟨s, hs, hr⟩ := hW
    exact ⟨s, Finset.subset_univ _, Finset.subset_univ _, hs, hr⟩
  open PEqualNP.Outside.L_clb_749_aux in
  have hform := build lab (by omega : 0 < P) l (Nat.clog 2 n) Finset.univ
    (by simpa using Nat.le_pow_clog (by decide : 1 < 2) n) l 0 (by omega) le_rfl h
  open PEqualNP.Outside.L_clb_749_aux in
  obtain ⟨op, lit, he⟩ := realize_heap hform
  refine ⟨_, op, lit, le_rfl, ?_⟩
  intro val hv hl S
  open PEqualNP.Outside.L_clb_749_aux in
  simpa [Stat] using he val hv hl S
