import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents


namespace PEqualNP.Outside.V_meta_124146__k12

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def live : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live k s ∨
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
        ∃ rest : Finset α, s = insert a (insert b rest) ∧ live k (insert z rest)) ∨
      (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
        ∃ rest : Finset α, s = insert a rest ∧ live k (insert z rest))

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem compress {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ s ⊆ av, live bop uop goal k s := by
  induction k generalizing av with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ av := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr (Or.inl ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a rest
        have hs : s ⊆ av := Finset.insert_subset ha hrest
        refine ⟨s, hs, Or.inr (Or.inr ⟨a, by simp [s], z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, _, b, _, _, z, _, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

theorem first_live {k : ℕ} {s : Finset α} (h : live bop uop goal (k + 1) s) :
    s = {goal} ∨
    (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live bop uop goal k (insert z rest)) ∨
    (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
      ∃ rest : Finset α, s = insert a rest ∧ live bop uop goal k (insert z rest)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step | ustep
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩ | ⟨a, ha, z, hz, hn, r, hs, tail⟩
      · exact Or.inl done
      · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩)
      · exact Or.inr (Or.inr ⟨a, ha, z, hz, hn, r, hs, Or.inl tail⟩)
    · exact Or.inr (Or.inl step)
    · exact Or.inr (Or.inr ustep)

theorem live_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, _, rest, rfl, tail⟩ | ⟨a, ha, z, hz, _, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨a, ha, huop a w hz hD⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem live_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) (hc : s.card = k + 1) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · have := live_card skip; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      have hcard' : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      obtain ⟨w, hw, hD⟩ := ih tail hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

end Live

section Lists

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

theorem ins_perm (w : ℕ) (l : List ℕ) : (ins w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    unfold ins
    by_cases h : Nat.ble w x = true
    · simp [h]
    · simp only [h]
      exact (ih.cons x).trans (.swap _ _ _)

theorem ins_toFinset (w : ℕ) (l : List ℕ) : (ins w l).toFinset = insert w l.toFinset := by
  ext x; simp [(ins_perm w l).mem_iff]

theorem ins_nodup {w : ℕ} {l : List ℕ} (hw : w ∉ l) (hn : l.Nodup) : (ins w l).Nodup :=
  (ins_perm w l).nodup_iff.mpr (List.nodup_cons.mpr ⟨hw, hn⟩)

theorem mem_ins {w x : ℕ} {l : List ℕ} : x ∈ ins w l ↔ x = w ∨ x ∈ l := by
  simpa using (ins_perm w l).mem_iff (a := x)

theorem ins_length (w : ℕ) (l : List ℕ) : (ins w l).length = l.length + 1 := by
  simpa using (ins_perm w l).length_eq

def sortL : List ℕ → List ℕ
  | [] => []
  | x :: xs => ins x (sortL xs)

theorem sortL_perm (l : List ℕ) : (sortL l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (ins_perm x (sortL xs)).trans (ih.cons x)

theorem sortL_toFinset (l : List ℕ) : (sortL l).toFinset = l.toFinset := by
  ext x; simp [(sortL_perm l).mem_iff]

theorem sortL_nodup {l : List ℕ} (hn : l.Nodup) : (sortL l).Nodup :=
  (sortL_perm l).nodup_iff.mpr hn

theorem singleton_list {goal : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

end Lists

section FastP

def P : ℕ := 275
def M60 : ℕ := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def P60 : ℕ := 0x800000000000000000000000000000000000000000000000000000000000000000000
def M2 : ℕ := 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def NGOAL : ℕ := 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000
def NT : Bool := false

lemma hM60_def : M60 = 2 ^ P - 1 := by decide +kernel
lemma hP60_def : P60 = 2 ^ P := by decide +kernel
lemma hM2_def : M2 = 2 ^ (2 * P) - 1 := by decide +kernel
lemma hNGOAL_def : M2 ^^^ M60 = NGOAL := by decide +kernel
lemma hM60_proper : M60 ≠ 0 ∧ M60 ≠ M2 := by decide +kernel

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

lemma testBit_M60 (r : ℕ) : M60.testBit r = decide (r < P) := by
  rw [hM60_def, Nat.testBit_two_pow_sub_one]

lemma testBit_M2 (r : ℕ) : M2.testBit r = decide (r < 2 * P) := by
  rw [hM2_def, Nat.testBit_two_pow_sub_one]

def bopP (a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2)
def uopP (a : ℕ) : Finset ℕ := if NT then ({M2 ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2) else ∅

theorem bopP_comm (a b : ℕ) : bopP a b = bopP b a := by
  simp [bopP, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def nneg (x : ℕ) : ℕ := Nat.xor M2 x

def nsep0 (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.xor M60 (Nat.mod (Nat.shiftRight x P) P60))

def nsepA (x : ℕ) : ℕ :=
  Nat.land (Nat.xor M60 (Nat.mod x P60)) (Nat.mod (Nat.shiftRight x P) P60)

def nsep1 (x : ℕ) : ℕ :=
  Nat.xor (Nat.mod x P60) (Nat.mod (Nat.shiftRight x P) P60)

def nsep (d : Bool) (x : ℕ) : ℕ := Bool.rec (nsep0 x) (nsep1 x) d

def ncuts (d : Bool) (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : ℕ) (ws : List ℕ) : ncuts d (w :: ws) = (nsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List ℕ) :
    ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_nsep0 (x r : ℕ) :
    (nsep0 x).testBit r = (decide (r < P) && (x.testBit r && !(x.testBit (P + r)))) := by
  unfold nsep0
  rw [land_eq, mod_eq, xor_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_mod_two_pow, Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsepA (x r : ℕ) :
    (nsepA x).testBit r = (decide (r < P) && (!(x.testBit r) && x.testBit (P + r))) := by
  unfold nsepA
  rw [land_eq, xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsep1 (x r : ℕ) :
    (nsep1 x).testBit r = (decide (r < P) && (x.testBit r != x.testBit (P + r))) := by
  unfold nsep1
  rw [xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_xor,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_ncuts (d : Bool) (ws : List ℕ) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (nsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def len (ws : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem len_eq (ws : List ℕ) : len ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change len _ + 1 = _ + 1; rw [ih]

def memN (w : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => Bool.rec ih true (Nat.beq w x)) ws

theorem memN_eq (w : ℕ) (ws : List ℕ) : memN w ws = ws.contains w := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memN w xs) true (Nat.beq w x) = _
    rw [brec, ih, List.contains_cons]
    have hq : Nat.beq w x = (w == x) := rfl
    rw [hq]; cases w == x <;> simp

def isFresh (w : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec (Bool.rec (Bool.rec true false (memN w ws)) false (Nat.beq w M2)) false (Nat.beq w 0)

def orB (x y : Bool) : Bool := Bool.rec y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by cases w <;> rfl

def frcT {α : Type} (w : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frcT_eq {α : Type} (w : ℕ) (k : ℕ → α) : frcT w k = k w := by cases w <;> rfl

def disjPairGo (ws : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) M60)
    (fun w tl ih =>
      frcT (nsep0 w) (fun w0 =>
      frcT (nsepA w) (fun wA =>
      frcT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec
          (frc (Nat.lor r0 w0) (fun r1 =>
           frc (Nat.lor sA wA) (fun s1 =>
             Bool.rec
               (Bool.rec
                 (orB
                   (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                   (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
                 (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                 (Nat.beq s1 sA))
               (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) M60)))))
    ws

def disjPair (ws : List ℕ) : Bool :=
  Bool.rec (disjPairGo ws 0 0) true (Nat.beq (ncuts false ws) M60)

def isGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a M60) (fun _ _ _ => false) t) ws

theorem isGoal_eq (ws : List ℕ) : isGoal ws = (ws == [M60]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoal]; rfl
    | cons _ _ => simp [isGoal]

def reach1 (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a M60) (Bool.rec false (Nat.beq a NGOAL) NT))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a b) M60) (Nat.beq (Nat.lor a b) M60))
        (fun _ _ _ => false) t2)
      t)
    ws

def revK (xs acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc)) xs acc
theorem revK_eq (xs : List ℕ) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k
theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro k
    change Bool.rec (motive := fun _ => Bool) (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) = _
    rw [brec, ih]; by_cases h : Nat.ble w x = true <;> simp [ins, h]

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)
theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call; cases next c <;> rfl

def callChk (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (call next c) (Bool.rec false (call next c) (disjPair c)) chkS)
    (Bool.rec false (call next c) (Nat.beq (ncuts false c) M60))
    chkT

def uOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) : Bool :=
  frc (nneg a) (fun w2 =>
    Bool.rec false
      (revK pre post (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next c)))
            (Nat.ble (Nat.succ sz) maxNext))))
      (isFresh w2 ws))

def uAux (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (rest pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post))
    rest pre preCut

def uScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  uAux d maxNext (len ws) next ws ws [] 0

def bOneS (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  frc w (fun w2 =>
    Bool.rec false
      (revK mid post (fun m => revK pre m (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk false (Bool.rec false (Nat.beq sz maxNext) d) next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble (Nat.sub sz 1) maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sa) M60))
            (Nat.ble sz maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sb) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next c))))
            (Nat.ble (Nat.succ sz) maxNext)))))))
      (isFresh w2 ws))

def anyP (d : Bool) (maxNext sz w base sa sb : ℕ) : Bool :=
  orB (Bool.rec false (Nat.beq (Nat.lor (nsep d w) base) M60) (Nat.ble (Nat.sub sz 1) maxNext))
    (orB (Bool.rec false
        (orB (Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60) (Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60))
        (Nat.ble sz maxNext))
      (Nat.ble (Nat.succ sz) maxNext))

def bOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  Bool.rec false (bOneS d maxNext sz next ws a b sa sb base pre mid post w) (anyP d maxNext sz w base sa sb)

def bPair (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.land a b))
      (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.lor a b))

def innerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep d b))) true
        (P a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post))
    rest mid midCut

def outerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (ws pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (innerAux d P a (nsep d a) pre preCut rest [] 0))
    ws pre preCut

def bScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  outerAux d (bPair d maxNext (len ws) next ws) ws [] 0

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  let tight := Bool.rec true (Nat.beq sz cap) NT
  orB (isGoal ws)
    (Bool.rec
      (orB (bScan true (Nat.succ k1) next ws)
           (uScan true (Nat.succ k1) next ws))
      (Bool.rec false (bScan false (Nat.succ k1) next ws)
        (Nat.beq (ncuts false ws) M60))
      tight)

def nopt1 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    reach1
    (fun k ih ws => stepF (Nat.succ k) ih ws)

def nopt : ℕ → List ℕ → Bool
  | 0, ws => isGoal ws
  | k + 1, ws => nopt1 k ws

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def keepChk (chkT chkS : Bool) (c : List ℕ) : List (List ℕ) :=
  if chkT then (if Nat.beq (ncuts false c) M60 then [c] else [])
  else if chkS then (if disjPair c then [c] else [])
  else [c]

theorem callChk_eq (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) :
    callChk chkT chkS next c = (keepChk chkT chkS c).any next := by
  unfold callChk keepChk; simp only [brec, call_eq]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) M60 <;> cases disjPair c <;> simp

def kidsBOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if isFresh w ws then
    (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk false (d && Nat.beq sz maxNext) (ins w r) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins a r)) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins b r)) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a (ins b r))) else [])
  else []

def innerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | b :: post, mid, midCut =>
      let sb := nsep d b
      let base := Nat.lor (Nat.lor preCut midCut) (ncuts d post)
      let r := rOf pre mid post
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.land a b) ++
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.lor a b) ++
      innerKids d maxNext sz ws a sa pre preCut post (b :: mid) (Nat.lor midCut sb)

def outerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: rest, pre, preCut =>
      let sa := nsep d a
      innerKids d maxNext sz ws a sa pre preCut rest [] 0 ++
      outerKids d maxNext sz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a base : ℕ) (r : List ℕ) : List (List ℕ) :=
  let w := nneg a
  if isFresh w ws then
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w r) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a r)) else [])
  else []

def uKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: post, pre, preCut =>
      kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post) ++
      uKids d maxNext sz ws post (a :: pre) (Nat.lor preCut (nsep d a))

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  if !NT || Nat.beq sz cap then
    if Nat.beq (ncuts false ws) M60 then outerKids false (Nat.succ k1) sz ws ws [] 0 else []
  else
    outerKids true (Nat.succ k1) sz ws ws [] 0 ++ uKids true (Nat.succ k1) sz ws ws [] 0

def expand (k1 : ℕ) (L : List (List ℕ)) : List (List ℕ) := L.flatMap (kidsL k1)

theorem bOneS_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOneS d maxNext sz next ws a b sa sb base pre mid post w =
      (kidsBOne d maxNext sz ws a b sa sb base (rOf pre mid post) w).any next := by
  unfold bOneS kidsBOne rOf
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh w ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble (Nat.sub sz 1) maxNext <;> cases Nat.beq (Nat.lor (nsep _ w) base) M60 <;>
     cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sa) M60 <;>
     cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sb) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp [Bool.or_assoc])

theorem bOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOne d maxNext sz next ws a b sa sb base pre mid post w =
      (kidsBOne d maxNext sz ws a b sa sb base (rOf pre mid post) w).any next := by
  unfold bOne
  rw [bOneS_eq]
  cases h : anyP d maxNext sz w base sa sb
  · show false = _
    revert h
    unfold anyP kidsBOne
    simp only [orB_eq, brec]
    cases isFresh w ws
    · simp
    · cases Nat.ble (Nat.sub sz 1) maxNext <;> cases Nat.beq (Nat.lor (nsep d w) base) M60 <;>
      cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60 <;>
      cases Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60 <;>
      cases Nat.ble (Nat.succ sz) maxNext <;> simp
  · rfl

theorem innerAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    ∀ rest mid midCut,
      innerAux d (bPair d maxNext sz next ws) a sa pre preCut rest mid midCut =
        (innerKids d maxNext sz ws a sa pre preCut rest mid midCut).any next := by
  intro rest; induction rest with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid midCut
    change Bool.rec (motive := fun _ => Bool)
      (innerAux d (bPair d maxNext sz next ws) a sa pre preCut post (b :: mid) (Nat.lor midCut (nsep d b))) true
      (bPair d maxNext sz next ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post) = _
    rw [brec, ih]; simp only [innerKids, bPair, orB_eq, bOne_eq, List.any_append]
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.land a b)).any next <;>
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.lor a b)).any next <;> simp

theorem outerAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      outerAux d (bPair d maxNext sz next ws) rem pre preCut =
        (outerKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (outerAux d (bPair d maxNext sz next ws) rest (a :: pre) (Nat.lor preCut (nsep d a))) true
      (innerAux d (bPair d maxNext sz next ws) a (nsep d a) pre preCut rest [] 0) = _
    rw [brec, ih, innerAux_eq]; simp only [outerKids, List.any_append]
    cases (innerKids d maxNext sz ws a (nsep d a) pre preCut rest [] 0).any next <;> simp

theorem uOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) :
    uOne d maxNext sz next ws a base pre post =
      (kidsUOne d maxNext sz ws a base (pre.reverse ++ post)).any next := by
  unfold uOne kidsUOne
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh (nneg a) ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (nsep _ (nneg a)) base) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp)

theorem uAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      uAux d maxNext sz next ws rem pre preCut =
        (uKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux d maxNext sz next ws post (a :: pre) (Nat.lor preCut (nsep d a))) true
      (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post) = _
    rw [brec, ih, uOne_eq]; simp only [uKids, List.any_append]
    cases (kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post)).any next <;> simp

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = ((ws == [M60]) || (kidsL k1 ws).any next) := by
  unfold stepF kidsL bScan uScan
  rw [orB_eq, isGoal_eq]
  congr 1
  simp only [brec, orB_eq, outerAux_eq, uAux_eq]
  cases NT <;> cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;>
    cases Nat.beq (ncuts false ws) M60 <;> simp

theorem expand_refute (k : ℕ) (L : List (List ℕ))
    (h1 : L.all (fun ws => !(ws == [M60])) = true)
    (h2 : (expand (k + 1) L).all (fun c => !nopt (k + 1) c) = true) :
    L.all (fun ws => !nopt (k + 2) ws) = true := by
  rw [List.all_eq_true]; intro ws hws
  change !stepF (k + 1) (nopt (k + 1)) ws = true
  rw [stepF_eq]
  have hng : (ws == [M60]) = false := by simpa using List.all_eq_true.mp h1 ws hws
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL (k + 1) ws).any (nopt (k + 1))
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ expand (k + 1) L := List.mem_flatMap.mpr ⟨ws, hws, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

lemma bopP_sep (r : ℕ) (_hr : r < P) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r ≠ z.testBit (P + r)) :
    a.testBit r ≠ a.testBit (P + r) ∨ b.testBit r ≠ b.testBit (P + r) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma uopP_sep (r : ℕ) (hr : r < P) (a z : ℕ) (hz : z ∈ uopP a)
    (hd : z.testBit r ≠ z.testBit (P + r)) : a.testBit r ≠ a.testBit (P + r) := by
  unfold uopP at hz; split at hz
  · simp only [Finset.mem_filter, Finset.mem_singleton] at hz
    rcases hz with ⟨rfl, _⟩
    have hr1 : r < 2 * P := by omega
    have hr2 : P + r < 2 * P := by omega
    revert hd; simp only [Nat.testBit_xor, testBit_M2, hr1, hr2, decide_true]
    cases a.testBit r <;> cases a.testBit (P + r) <;> simp
  · simp at hz

lemma bopP_mon (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = true ∧ z.testBit (P + r) = false) :
    (a.testBit r = true ∧ a.testBit (P + r) = false) ∨ (b.testBit r = true ∧ b.testBit (P + r) = false) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma bopP_anti (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = false ∧ z.testBit (P + r) = true) :
    (a.testBit r = false ∧ a.testBit (P + r) = true) ∨ (b.testBit r = false ∧ b.testBit (P + r) = true) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma ncuts1_of_live {k : ℕ} {ws : List ℕ} (h : live bopP uopP M60 k ws.toFinset) :
    ncuts true ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r ≠ M60.testBit (P + r) := by rw [testBit_M60, testBit_M60]; simp [hr]
    obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r ≠ w.testBit (P + r)) hgd
      (bopP_sep r hr) (uopP_sep r hr) h
    refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
    change (nsep1 w).testBit r = true; rw [testBit_nsep1]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep1 w).testBit r = true at hw; rw [testBit_nsep1] at hw; simp [hr] at hw

lemma ncuts0_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : NT = false ∨ ws.length = k + 1) :
    ncuts false ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r = true ∧ M60.testBit (P + r) = false := by rw [testBit_M60, testBit_M60]; simp [hr]
    rcases hc with hnt | hc
    · obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) (by intro a z hz; simp [uopP, hnt] at hz) h
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
    · obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) h (by rw [List.toFinset_card_of_nodup hn, hc])
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep0 w).testBit r = true at hw; rw [testBit_nsep0] at hw; simp [hr] at hw

theorem live_slack1_split : ∀ k (s : Finset ℕ), live bopP uopP M60 k s → s.card = k →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r < P, (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true) := by
  intro k; induction k with
  | zero => intro s h hc; change s = {M60} at h; simp [h] at hc
  | succ k ih =>
    intro s h hc
    have hgd : ∀ r < P, M60.testBit r = true ∧ M60.testBit (P + r) = false := fun r hr => by
      rw [testBit_M60, testBit_M60]; simp [hr]
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ | ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) skip hc
      exact Or.inl ⟨w, hw, by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ k := by
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨insert a (insert b rest), ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopP_mon r a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
          · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
        · exact Or.inl ⟨w, by simp [hw'], by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : (insert a (insert b rest)).card = rest.card + 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = k := by rw [Finset.card_insert_of_notMem hzr]; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) tail ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz; rw [testBit_nsep0] at hw0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hw0
                rcases bopP_mon r a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
                · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => by simp [hu]),
              Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz; rw [testBit_nsepA] at hwA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hwA
                  rcases bopP_anti r a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, by rw [testBit_nsepA]; simp [hr, h1.1, h1.2]⟩
                  · exact Or.inr ⟨b, by simp, by rw [testBit_nsepA]; simp [hr, h2.1, h2.2]⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => by simp [hu]), hSrest.trans (fun u hu => by simp [hu]), hdisj, hcov⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      have ha_nr : a ∉ rest := by
        intro hm; rw [Finset.insert_eq_of_mem hm] at hc; omega
      have hsc : (insert a rest).card = rest.card + 1 := Finset.card_insert_of_notMem ha_nr
      have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      have hzeq : z = M2 ^^^ a := by
        unfold uopP at hz; split at hz
        · exact (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
        · simp at hz
      refine ⟨rest, {a}, fun u hu => by simp [hu], Finset.singleton_subset_iff.mpr (by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq] at hd
        have hr1 : r < 2 * P := by omega
        have hr2 : P + r < 2 * P := by omega
        rw [Nat.testBit_xor, testBit_M2, Nat.testBit_xor, testBit_M2] at hd
        simp only [hr1, hr2, decide_true] at hd
        rw [testBit_nsepA]; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
        cases ha1 : a.testBit r <;> cases ha2 : a.testBit (P + r) <;> simp_all
      · exact Or.inl ⟨w, hw', by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩

lemma suf_eq_M60 (rest : List ℕ) (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ rest.toFinset) (hS : S ⊆ rest.toFinset)
    (hcov : ∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true))
    (hhi : ∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) M60 = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hR hu), ?_⟩
      rw [testBit_nsep0] at hu0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hu0
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, hu0.1, hu0.2]
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hS hu), ?_⟩
      rw [testBit_nsepA] at huA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at huA
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, huA.1, huA.2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (nsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (nsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨u, _, hu⟩ := List.any_eq_true.mp hq
        change (nsep1 u).testBit r = true at hu; rw [testBit_nsep1] at hu; simp [hr] at hu
    simp [h1, h2, h3]

lemma disjPairGo_of_split : ∀ (ws : List ℕ), ws.Nodup →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ ws.toFinset → S ⊆ ws.toFinset → Disjoint R S →
      (∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true)) →
      (∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) M60 = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, testBit_M60]
    by_cases hr : r < P
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd R S r0 sA hR hS hdisj hcov hhi
    obtain ⟨hw_nr, hrest_nd⟩ := List.nodup_cons.mp hnd
    change (frcT (nsep0 w) (fun w0 => frcT (nsepA w) (fun wA => frcT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (frc (Nat.lor r0 w0) (fun r1 => frc (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) M60))))) r0 sA = true
    simp only [frcT_eq, frc_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) M60 = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ (w :: rest).toFinset → A.erase w ⊆ rest.toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, P ≤ r → (Nat.lor r0 (nsep0 w)).testBit r = false ∧ sA.testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsep0]
        simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, P ≤ r → r0.testBit r = false ∧ (Nat.lor sA (nsepA w)).testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsepA]
        simp [h1, h2, hlt]
      have hcov_R : w ∉ S → ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S, (nsepA u).testBit r = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
        · right; right; right; exact ⟨u, hu, huA⟩
      have hcov_S : w ∉ R → ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
          (∃ u ∈ R, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu0⟩
        · by_cases huw : u = w
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 (nsep0 w)) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 (nsep0 w) = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
            (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, hu0]; simp
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
          · by_cases huw : u = w
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
        have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hrest_nd (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (nsepA w)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (nsepA w) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
            · by_cases huw : u = w
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, huA]; simp
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
          have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hrest_nd (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w ∈ S
          · right
            have hwR : w ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_M60 rest R (S.erase w) r0 (Nat.lor sA (nsepA w)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd R (S.erase w) r0 (Nat.lor sA (nsepA w))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_M60 rest (R.erase w) S (Nat.lor r0 (nsep0 w)) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd (R.erase w) S (Nat.lor r0 (nsep0 w)) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : ws.length = k) : disjPair ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) M60 = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨R, S, hR, hS, hdisj, hcov⟩ := live_slack1_split k ws.toFinset h (by rw [List.toFinset_card_of_nodup hn, hc])
    exact disjPairGo_of_split ws hn R S 0 0 hR hS hdisj (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma hNGOAL_inv (x : ℕ) (hx : M2 ^^^ x = M60) : x = NGOAL := by
  rw [← hNGOAL_def, ← hx, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

lemma reach1_complete {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 1 ws.toFinset) : reach1 ws = true := by
  rcases h with h0 | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · have := singleton_list hn h0; subst this; simp [reach1, orB_eq]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a, b} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    have hlen : ws.length = 2 := by rw [← List.toFinset_card_of_nodup hn, hs', Finset.card_pair hab]
    match ws, hlen, hs' with
    | [x, y], _, hs' =>
      have hxy_fs : ({x, y} : Finset ℕ) = {a, b} := by simpa using hs'
      have hxy : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        have hx : x ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        have hy : y ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        have hne : x ≠ y := by simpa using (List.nodup_cons.mp hn).1
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact absurd rfl hne | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
      simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hz.1 with he | he <;> simp [reach1, orB_eq, ← he]
      · rcases hz.1 with he | he
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [Nat.and_comm, ← he]
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [Nat.or_comm, ← he]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    unfold uopP at hz; split at hz
    · rename_i hnt
      simp only [Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = NGOAL := hNGOAL_inv a hz.1.symm
      subst hae
      have := singleton_list hn hs'; subst this; simp [reach1, orB_eq, hnt]
    · simp at hz

lemma mem_innerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws pre : List ℕ} {preCut : ℕ} :
    ∀ (l1 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.lor a b)) →
      c ∈ innerKids d maxNext sz ws a (nsep d a) pre preCut (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, innerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, innerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_outerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (l1 post : List ℕ) (c : List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.lor a b)) →
      c ∈ outerKids d maxNext sz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, outerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_innerKids_app l1 [] 0 post c (by simpa [lor_eq, Nat.zero_or] using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, outerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_uKids_app {d : Bool} {maxNext sz a : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : List ℕ),
      c ∈ kidsUOne d maxNext sz ws a (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d post))
            ((l0.reverse ++ acc).reverse ++ post) →
      c ∈ uKids d maxNext sz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, uKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    exact Or.inl hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, uKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma split_two {ws : List ℕ} {a b : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post,
      ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      obtain ⟨l1, post, hxs⟩ := List.append_of_mem hb'
      exact ⟨[], l1, post, Or.inl (by simp [hxs])⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨l1, post, hxs⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr (by simp [hxs])⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

lemma isFresh_true {w : ℕ} {ws : List ℕ} (h0 : w ≠ 0) (h1 : w ≠ M2) (hm : w ∉ ws) :
    isFresh w ws = true := by
  unfold isFresh; simp only [brec, memN_eq]
  have hb0 : Nat.beq w 0 = false := by
    cases h : Nat.beq w 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have hb1 : Nat.beq w M2 = false := by
    cases h : Nat.beq w M2
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  simp [hb0, hb1, hm]

lemma ncuts_ins (d : Bool) (w : ℕ) (l : List ℕ) : ncuts d (ins w l) = nsep d w ||| ncuts d l := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_lor, testBit_ncuts]
  cases h : (nsep d w).testBit r
  · simp only [Bool.false_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]
  · simp only [Bool.true_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]

theorem step_kidsL {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (h : live bopP uopP M60 (k + 2) ws.toFinset)
    (hng : ws ≠ [M60]) :
    ∃ c ∈ kidsL (k + 1) ws, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset ∧
      (∀ Q : ℕ → Prop, (∀ w ∈ ws, Q w) → (∀ a b, Q a → Q b → ∀ z ∈ bopP a b, Q z) → ∀ w ∈ c, Q w) := by
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ |
      ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · exact absurd (singleton_list hn done) hng
  · have hcard := live_card h; rw [List.toFinset_card_of_nodup hn] at hcard
    have htcard := live_card tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hzp : z ≠ 0 ∧ z ≠ M2 := (Finset.mem_filter.mp hz).2
    have hfr : isFresh z ws = true := isFresh_true hzp.1 hzp.2 (fun hm => hout (List.mem_toFinset.mpr hm))
    have go : ∀ {d : Bool} {a b : ℕ} {l0 l1 post : List ℕ},
        ws = l0 ++ (a :: (l1 ++ (b :: post))) →
        ws.toFinset = insert a (insert b rest) →
        z ∈ bopP a b →
        (∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts d c = M60) →
        ∃ c ∈ outerKids d (k + 2) ws.length ws ws [] 0, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset ∧
          (∀ Q : ℕ → Prop, (∀ w ∈ ws, Q w) → (∀ a b, Q a → Q b → ∀ z ∈ bopP a b, Q z) → ∀ w ∈ c, Q w) := by
      intro d a b l0 l1 post hws hset hz' hcut_c
      let r := l0 ++ (l1 ++ post)
      have hperm : ws.Perm (a :: b :: r) := by
        rw [hws]
        have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
        have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ (l1 ++ post))) := by
          simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
        exact p1.trans (p2.cons a)
      have habr := hperm.nodup_iff.mp hn
      have hr_nd : r.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2
      have ha_nr : a ∉ r := fun hm => (List.nodup_cons.mp habr).1 (List.mem_cons_of_mem _ hm)
      have hb_nr : b ∉ r := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).1
      have hab' : a ≠ b := fun he => (List.nodup_cons.mp habr).1 (by simp [he])
      have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
      have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
        simp [r, ncuts_append, Nat.or_assoc]
      have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a ∧ v ≠ b := by
        intro v
        have hbase : ws.toFinset = insert a (insert b r.toFinset) := by ext x; simp [hperm.mem_iff]
        have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b rest) := by rw [← hbase, ← hset]
        simp only [Finset.mem_insert, List.mem_toFinset] at he
        constructor
        · intro hv
          have hne1 : v ≠ a := fun h => ha_nr (h ▸ hv)
          have hne2 : v ≠ b := fun h => hb_nr (h ▸ hv)
          rcases he.mp (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact ⟨hr, hne1, hne2⟩
        · rintro ⟨hv, hne1, hne2⟩
          rcases he.mpr (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact hr
      have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
          ((kept = r ∧ ws.length - 1 ≤ k + 2) ∨
           (kept = ins a r ∧ ws.length ≤ k + 2) ∨
           (kept = ins b r ∧ ws.length ≤ k + 2) ∨
           (kept = ins a (ins b r) ∧ ws.length + 1 ≤ k + 2)) := by
        by_cases ha' : a ∈ rest <;> by_cases hb' : b ∈ rest
        · have hnd : (ins a (ins b r)).Nodup := ins_nodup (by simp [mem_ins, hab', ha_nr]) (ins_nodup hb_nr hr_nd)
          have hfs : (ins a (ins b r)).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 2 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length, ins_length]
          exact ⟨ins a (ins b r), hnd, hfs, Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))⟩
        · have hnd : (ins a r).Nodup := ins_nodup ha_nr hr_nd
          have hfs : (ins a r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins a r, hnd, hfs, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
        · have hnd : (ins b r).Nodup := ins_nodup hb_nr hr_nd
          have hfs : (ins b r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins b r, hnd, hfs, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩
        · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all,
            Or.inl ⟨rfl, by omega⟩⟩
      obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
      have hz_nk : z ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
      let c := ins z kept
      have hnc : c.Nodup := ins_nodup hz_nk hnk
      have hfc : c.toFinset = insert z rest := by rw [ins_toFinset, hfk]
      have hQ : ∀ Q : ℕ → Prop, (∀ w ∈ ws, Q w) → (∀ a b, Q a → Q b → ∀ z ∈ bopP a b, Q z) → ∀ w ∈ c, Q w := by
        intro Q hQw hQb w hw
        have hw' : w ∈ insert z rest := by rw [← hfc]; exact List.mem_toFinset.mpr hw
        rcases Finset.mem_insert.mp hw' with hwz | hwr
        · rw [hwz]; exact hQb a b (hQw a (by rw [hws]; simp)) (hQw b (by rw [hws]; simp)) z hz'
        · exact hQw w (List.mem_toFinset.mp (by rw [hset]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwr)))
      have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
      have hcut : ncuts d c = M60 := hcut_c c hnc hfc
      have hmem_chk : ∀ chkT chkS : Bool,
          (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
          c ∈ keepChk chkT chkS c := by
        intro chkT chkS hT hS; unfold keepChk; cases chkT
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases chkS
          · simp
          · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
        · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
      have hbin : c ∈ kidsBOne d (k + 2) ws.length ws a b (nsep d a) (nsep d b) (ncuts d r) r z := by
        unfold kidsBOne
        simp only [hfr, ↓reduceIte, List.mem_append]
        rcases hform with ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩
        · have hq : nsep d z ||| ncuts d r = M60 := by simpa [c, ncuts_ins] using hcut
          left; left; left
          have hcond : (Nat.ble (Nat.sub ws.length 1) (k + 2) && Nat.beq (Nat.lor (nsep d z) (ncuts d r)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk false (d && Nat.beq ws.length (k + 2)) (by simp) (fun h => by
            have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2
            simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d a = M60 := by
            have hc' : nsep d z ||| (nsep d a ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d a).testBit i <;> rfl
          left; left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d a)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d b = M60 := by
            have hc' : nsep d z ||| (nsep d b ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d b).testBit i <;> rfl
          left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d b)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · right
          have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hle
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 2)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      have hmem : c ∈ outerKids d (k + 2) ws.length ws ws [] 0 := by
        have htmp : c ∈ outerKids d (k + 2) ws.length ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
          apply mem_outerKids_app l0 [] 0 l1 post c
          have hrEq : rOf (l0.reverse ++ []) l1.reverse post = r := by simp [rOf, r]
          rw [hrEq, hbase_cut, land_eq, lor_eq]
          have hzop := (Finset.mem_filter.mp hz').1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzop
          rcases hzop with rfl | rfl
          · exact Or.inl hbin
          · exact Or.inr hbin
        rwa [← hws] at htmp
      exact ⟨c, hmem, hnc, hlive_c, hQ⟩
    unfold kidsL; simp only [len_eq]
    split_ifs with htight hcut0
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have hcut_child : ∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts false c = M60 := by
        intro c hnc hfc
        have hlc : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
        rcases htight with hnt | hlen
        · exact ncuts0_of_live hnc hlc (Or.inl hnt)
        · have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.toFinset_card_of_nodup hn, hs]
            have h1 := Finset.card_insert_le a (insert b rest)
            have h2 := Finset.card_insert_le b rest; omega
          have hclen : c.length = k + 2 := by
            rw [← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hnc hlc (Or.inr hclen)
      obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · exact go hws hs hz hcut_child
      · exact go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) hcut_child
    · exfalso
      simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have h0 := ncuts0_of_live hn h htight; simp [h0] at hcut0
    · obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · obtain ⟨c, hc, hrest⟩ := go hws hs hz (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hrest⟩
      · obtain ⟨c, hc, hrest⟩ := go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hrest⟩
  · have hnt : NT = true := by
      unfold uopP at hz; split at hz
      · assumption
      · simp at hz
    exact absurd hnt (by simp [NT])

theorem nopt_complete : ∀ k (ws : List ℕ), ws.Nodup → live bopP uopP M60 k ws.toFinset →
    nopt k ws = true := by
  intro k; induction k with
  | zero => intro ws hn h; simp [nopt, isGoal_eq, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact fun ws hn h => reach1_complete hn h
    | succ k =>
      intro ws hn h
      change stepF (k + 1) (nopt (k + 1)) ws = true
      rw [stepF_eq, Bool.or_eq_true]
      by_cases hg : ws = [M60]
      · left; simp [hg]
      · right; rw [List.any_eq_true]
        obtain ⟨c, hc, hnc, hlc, _⟩ := step_kidsL hn h hg
        exact ⟨c, hc, ih c hnc hlc⟩

section Tight

lemma hPv : P = 275 := rfl

def Cons (w : ℕ) : Prop :=
  ∀ r, r < P → (w.testBit r = w.testBit (r % 11)) ∧ (w.testBit (P + r) = w.testBit (P + r / 11 * 11))

def consB (w : ℕ) : Bool :=
  (List.range P).all (fun r => (w.testBit r == w.testBit (r % 11)) && (w.testBit (P + r) == w.testBit (P + r / 11 * 11)))

theorem cons_of_consB {w : ℕ} (h : consB w = true) : Cons w := by
  intro r hr
  have h1 := List.all_eq_true.mp h r (List.mem_range.mpr hr)
  simpa using h1

theorem cons_bop {a b z : ℕ} (ha : Cons a) (hb : Cons b) (hz : z ∈ bopP a b) : Cons z := by
  have hzop := (Finset.mem_filter.mp hz).1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzop
  intro r hr
  rcases hzop with rfl | rfl
  · exact ⟨by rw [Nat.testBit_land, Nat.testBit_land, (ha r hr).1, (hb r hr).1],
           by rw [Nat.testBit_land, Nat.testBit_land, (ha r hr).2, (hb r hr).2]⟩
  · exact ⟨by rw [Nat.testBit_lor, Nat.testBit_lor, (ha r hr).1, (hb r hr).1],
           by rw [Nat.testBit_lor, Nat.testBit_lor, (ha r hr).2, (hb r hr).2]⟩

def OwnerOK (s : Finset ℕ) (o : ℕ → ℕ) : Prop :=
  (∀ r, r < P → o r ∈ s ∧ (o r).testBit r = true ∧ (o r).testBit (P + r) = false) ∧
  (∀ r1 r2 q, r1 < P → r2 < P → q < P → q / 11 = r1 / 11 → q % 11 = r2 % 11 → o r1 = o r2 → o q = o r1)

theorem owner_split (rest : Finset ℕ) (a b z : ℕ) (o' : ℕ → ℕ) (sel : ℕ → Bool)
    (hab : a ≠ b) (har : a ∉ rest) (hbr : b ∉ rest) (ho : OwnerOK (insert z rest) o')
    (hsa : ∀ r, r < P → o' r = z → sel r = true → a.testBit r = true ∧ a.testBit (P + r) = false)
    (hsb : ∀ r, r < P → o' r = z → sel r = false → b.testBit r = true ∧ b.testBit (P + r) = false)
    (hsel : ∀ r1 r2 q, r1 < P → r2 < P → q < P → q / 11 = r1 / 11 → q % 11 = r2 % 11 →
      sel r1 = sel r2 → sel q = sel r1) :
    ∃ o, OwnerOK (insert a (insert b rest)) o := by
  obtain ⟨ho1, ho2⟩ := ho
  refine ⟨fun r => if o' r = z then (if sel r = true then a else b) else o' r, ?_, ?_⟩
  · intro r hr
    obtain ⟨hm, ht, hf⟩ := ho1 r hr
    by_cases h : o' r = z
    · cases hs : sel r
      · have h3 := hsb r hr h hs
        simp only [h, hs, ↓reduceIte, Bool.false_eq_true]
        exact ⟨by simp, h3.1, h3.2⟩
      · have h3 := hsa r hr h hs
        simp only [h, hs, ↓reduceIte]
        exact ⟨by simp, h3.1, h3.2⟩
    · simp only [h, ↓reduceIte]
      refine ⟨?_, ht, hf⟩
      rcases Finset.mem_insert.mp hm with h1 | h1
      · exact absurd h1 h
      · simp [h1]
  · intro r1 r2 q h1 h2 hq hrow hcol heq
    simp only at heq ⊢
    by_cases e1 : o' r1 = z <;> by_cases e2 : o' r2 = z
    · have hq' : o' q = z := (ho2 r1 r2 q h1 h2 hq hrow hcol (e1.trans e2.symm)).trans e1
      have hss : sel r1 = sel r2 := by
        simp only [e1, e2, ↓reduceIte] at heq
        cases hs1 : sel r1 <;> cases hs2 : sel r2 <;> simp_all
      have h3 := hsel r1 r2 q h1 h2 hq hrow hcol hss
      simp only [e1, hq', ↓reduceIte, h3]
    · exfalso
      simp only [e1, e2, ↓reduceIte] at heq
      have hm2 : o' r2 ∈ rest := by
        rcases Finset.mem_insert.mp (ho1 r2 h2).1 with h | h
        · exact absurd h e2
        · exact h
      cases hs : sel r1
      · simp only [hs, ↓reduceIte, Bool.false_eq_true] at heq
        exact hbr (by rw [heq]; exact hm2)
      · simp only [hs, ↓reduceIte] at heq
        exact har (by rw [heq]; exact hm2)
    · exfalso
      simp only [e1, e2, ↓reduceIte] at heq
      have hm1 : o' r1 ∈ rest := by
        rcases Finset.mem_insert.mp (ho1 r1 h1).1 with h | h
        · exact absurd h e1
        · exact h
      cases hs : sel r2
      · simp only [hs, ↓reduceIte, Bool.false_eq_true] at heq
        exact hbr (by rw [← heq]; exact hm1)
      · simp only [hs, ↓reduceIte] at heq
        exact har (by rw [← heq]; exact hm1)
    · simp only [e1, e2, ↓reduceIte] at heq
      have hq' : o' q = o' r1 := ho2 r1 r2 q h1 h2 hq hrow hcol heq
      simp only [e1, ↓reduceIte, hq']

theorem tight_owner : ∀ k (s : Finset ℕ), live bopP uopP M60 k s → s.card = k + 1 →
    (∀ w ∈ s, Cons w) → ∃ o : ℕ → ℕ, OwnerOK s o := by
  intro k; induction k with
  | zero =>
    intro s h _ _; change s = {M60} at h; subst h
    refine ⟨fun _ => M60, fun r hr => ⟨by simp, ?_, ?_⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
    · rw [testBit_M60]; simp [hr]
    · rw [testBit_M60]; simp
  | succ k ih =>
    intro s h hc hcons
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · have := live_card skip; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      have hcard' : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      have har : a ∉ rest := by
        intro hm
        have h3 : insert a (insert b rest) = insert b rest := Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hm)
        rw [h3] at hc; omega
      have hbr : b ∉ rest := by
        intro hm
        have h3 : insert b rest = rest := Finset.insert_eq_of_mem hm
        rw [h3] at hc
        have h4 := Finset.card_insert_le a rest; omega
      have hca : Cons a := hcons a (by simp)
      have hcb : Cons b := hcons b (by simp)
      have hcons' : ∀ w ∈ insert z rest, Cons w := by
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
        · exact cons_bop hca hcb hz
        · exact hcons w (by simp [hw])
      obtain ⟨o', ho⟩ := ih (insert z rest) tail hcard' hcons'
      have ho1 := ho.1
      have hzop := (Finset.mem_filter.mp hz).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzop
      rcases hzop with rfl | rfl
      · refine owner_split rest a b _ o' (fun r => !(a.testBit (P + r))) hab har hbr ho ?_ ?_ ?_
        · intro r hr hz' hs
          obtain ⟨_, ht, _⟩ := ho1 r hr
          rw [hz', Nat.testBit_land, Bool.and_eq_true] at ht
          exact ⟨ht.1, by simpa using hs⟩
        · intro r hr hz' hs
          obtain ⟨_, ht, hf⟩ := ho1 r hr
          rw [hz', Nat.testBit_land, Bool.and_eq_true] at ht
          rw [hz', Nat.testBit_land] at hf
          have hs' : a.testBit (P + r) = true := by simpa using hs
          rw [hs', Bool.true_and] at hf
          exact ⟨ht.2, hf⟩
        · intro r1 r2 q h1 h2 hq hrow _ _
          show (!(a.testBit (P + q))) = !(a.testBit (P + r1))
          rw [(hca q hq).2, hrow, ← (hca r1 h1).2]
      · refine owner_split rest a b _ o' (fun r => a.testBit r) hab har hbr ho ?_ ?_ ?_
        · intro r hr hz' hs
          obtain ⟨_, _, hf⟩ := ho1 r hr
          rw [hz', Nat.testBit_lor, Bool.or_eq_false_iff] at hf
          exact ⟨hs, hf.1⟩
        · intro r hr hz' hs
          obtain ⟨_, ht, hf⟩ := ho1 r hr
          rw [hz', Nat.testBit_lor, Bool.or_eq_false_iff] at hf
          rw [hz', Nat.testBit_lor] at ht
          have hs' : a.testBit r = false := hs
          rw [hs', Bool.false_or] at ht
          exact ⟨ht, hf.2⟩
        · intro r1 r2 q h1 h2 hq _ hcol hss
          have hss' : a.testBit r1 = a.testBit r2 := hss
          show a.testBit q = a.testBit r1
          rw [(hca q hq).1, hcol, ← (hca r2 h2).1]; exact hss'.symm
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

def twosGo (ws : List ℕ) : ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ tw => tw)
    (fun w _ ih on tw => ih (Nat.lor on (nsep0 w)) (Nat.lor tw (Nat.land on (nsep0 w)))) ws

theorem twosGo_cons (x : ℕ) (tl : List ℕ) (on tw : ℕ) :
    twosGo (x :: tl) on tw = twosGo tl (on ||| nsep0 x) (tw ||| (on &&& nsep0 x)) := rfl

theorem twosGo_spec : ∀ (ws : List ℕ) (on tw r : ℕ), (twosGo ws on tw).testBit r = false →
    tw.testBit r = false ∧ (on.testBit r = true → ∀ w ∈ ws, (nsep0 w).testBit r = false) ∧
    (∀ w ∈ ws, ∀ w' ∈ ws, (nsep0 w).testBit r = true → (nsep0 w').testBit r = true → w = w') := by
  intro ws; induction ws with
  | nil =>
    intro on tw r h
    exact ⟨h, fun _ w hw => absurd hw List.not_mem_nil, fun w hw => absurd hw List.not_mem_nil⟩
  | cons x tl ih =>
    intro on tw r h
    rw [twosGo_cons] at h
    obtain ⟨h1, h2, h3⟩ := ih _ _ r h
    rw [Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_false_iff] at h1
    rw [Nat.testBit_lor] at h2
    refine ⟨h1.1, ?_, ?_⟩
    · intro hon w hw
      rcases List.mem_cons.mp hw with e | hw1
      · rw [e]; have h4 := h1.2; rw [hon, Bool.true_and] at h4; exact h4
      · exact h2 (by rw [hon]; rfl) w hw1
    · intro w hw w' hw' hs hs'
      rcases List.mem_cons.mp hw with e1 | hw1 <;> rcases List.mem_cons.mp hw' with e2 | hw2
      · rw [e1, e2]
      · rw [e1] at hs; have h4 := h2 (by rw [hs]; simp) w' hw2; rw [hs'] at h4; exact Bool.noConfusion h4
      · rw [e2] at hs'; have h4 := h2 (by rw [hs']; simp) w hw1; rw [hs] at h4; exact Bool.noConfusion h4
      · exact h3 w hw1 w' hw2 hs hs'

def twos (ws : List ℕ) : ℕ := twosGo ws 0 0

def orsh (sh : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
    (fun s _ ih x => ih (Nat.lor x (Nat.shiftRight x s))) sh

theorem orsh_cons (s : ℕ) (t : List ℕ) (x : ℕ) : orsh (s :: t) x = orsh t (x ||| (x >>> s)) := rfl

theorem orsh_spec : ∀ (sh : List ℕ) (x i : ℕ), (orsh sh x).testBit i = true →
    ∃ e, e ≤ sh.sum ∧ x.testBit (i + e) = true := by
  intro sh; induction sh with
  | nil => intro x i h; exact ⟨0, Nat.zero_le _, h⟩
  | cons s t ih =>
    intro x i h
    rw [orsh_cons] at h
    obtain ⟨e, he, hb⟩ := ih _ _ h
    rw [Nat.testBit_lor, Nat.testBit_shiftRight, Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · exact ⟨e, by rw [List.sum_cons]; omega, hb⟩
    · exact ⟨s + e, by rw [List.sum_cons]; omega, by rw [show i + (s + e) = s + (i + e) by omega]; exact hb⟩

theorem orsh_spec_dvd (d : ℕ) : ∀ (sh : List ℕ), (∀ s ∈ sh, d ∣ s) → ∀ (x i : ℕ),
    (orsh sh x).testBit i = true → ∃ e, d ∣ e ∧ x.testBit (i + e) = true := by
  intro sh; induction sh with
  | nil => intro _ x i h; exact ⟨0, Nat.dvd_zero _, h⟩
  | cons s t ih =>
    intro hd x i h
    rw [orsh_cons] at h
    obtain ⟨e, he, hb⟩ := ih (fun s' hs' => hd s' (List.mem_cons_of_mem _ hs')) _ _ h
    rw [Nat.testBit_lor, Nat.testBit_shiftRight, Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · exact ⟨e, he, hb⟩
    · exact ⟨s + e, Nat.dvd_add (hd s List.mem_cons_self) he, by rw [show i + (s + e) = s + (i + e) by omega]; exact hb⟩

def SHR : List ℕ := [1,2,4,3]
def SHC : List ℕ := [11,22,44,88,99]
def LM : ℕ := 0x1002004008010020040080100200400801002004008010020040080100200400801
lemma hSHR : SHR.sum ≤ 10 := by decide
lemma hSHC : ∀ s ∈ SHC, 11 ∣ s := by decide
lemma hLMb : (List.range P).all (fun i => !(LM.testBit i) || Nat.beq (i % 11) 0) = true := by decide +kernel
lemma hLMlt : LM < 2 ^ P := by rw [← hP60_def]; decide +kernel

def sgB (u : ℕ) : ℕ := Nat.lor (Nat.land (orsh SHR u) LM) (Nat.shiftLeft (orsh SHC u) P)

def sgZ (u : ℕ) : ℕ := Bool.rec (sgB u) 0 (Nat.beq u 0)

def sg (nu w : ℕ) : ℕ := sgZ (Nat.land (nsep0 w) nu)

theorem sg_cases (nu w : ℕ) : sg nu w = 0 ∨
    sg nu w = ((orsh SHR ((nsep0 w) &&& nu)) &&& LM) ||| ((orsh SHC ((nsep0 w) &&& nu)) <<< P) := by
  unfold sg sgZ
  cases Nat.beq (Nat.land (nsep0 w) nu) 0
  · right; rfl
  · left; rfl

theorem sg_low {nu w i : ℕ} (hi : i < P) (h : (sg nu w).testBit i = true) :
    ∃ r, r < P ∧ r / 11 = i / 11 ∧ ((nsep0 w) &&& nu).testBit r = true := by
  rcases sg_cases nu w with h0 | h0
  · rw [h0, Nat.zero_testBit] at h; exact Bool.noConfusion h
  rw [h0, Nat.testBit_lor, Nat.testBit_shiftLeft] at h
  have hge : decide (i ≥ P) = false := by simp; omega
  rw [hge, Bool.false_and, Bool.or_false, Nat.testBit_land, Bool.and_eq_true] at h
  obtain ⟨e, he, hb⟩ := orsh_spec SHR _ i h.1
  have hlm := List.all_eq_true.mp hLMb i (List.mem_range.mpr hi)
  rw [h.2] at hlm
  have him : i % 11 = 0 := by simpa using hlm
  have hsr := hSHR
  have hb2 := hb
  rw [Nat.testBit_land, Bool.and_eq_true, testBit_nsep0] at hb2
  have hrP : i + e < P := by
    have h5 := hb2.1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h5; exact h5.1
  exact ⟨i + e, hrP, by omega, hb⟩

theorem sg_high {nu w j : ℕ} (h : (sg nu w).testBit (P + j) = true) :
    ∃ r, r < P ∧ r % 11 = j % 11 ∧ ((nsep0 w) &&& nu).testBit r = true := by
  rcases sg_cases nu w with h0 | h0
  · rw [h0, Nat.zero_testBit] at h; exact Bool.noConfusion h
  rw [h0, Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_land] at h
  have hlm : LM.testBit (P + j) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hLMlt (Nat.pow_le_pow_right (by decide) (Nat.le_add_right P j)))
  have hge : decide (P + j ≥ P) = true := by simp
  rw [hlm, Bool.and_false, Bool.false_or, hge, Bool.true_and, Nat.add_sub_cancel_left] at h
  obtain ⟨e, ⟨c, rfl⟩, hb⟩ := orsh_spec_dvd 11 SHC hSHC _ j h
  have hb2 := hb
  rw [Nat.testBit_land, Bool.and_eq_true, testBit_nsep0] at hb2
  have hrP : j + 11 * c < P := by
    have h5 := hb2.1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h5; exact h5.1
  exact ⟨j + 11 * c, hrP, by omega, hb⟩

def confV (v : ℕ) : Bool :=
  Bool.rec (Bool.rec true false (Nat.beq (Nat.shiftRight v P) 0)) false (Nat.beq (Nat.mod v P60) 0)

def conf (x y : ℕ) : Bool := confV (Nat.land x y)

theorem conf_true {x y : ℕ} (h : conf x y = true) :
    (∃ i, i < P ∧ x.testBit i = true ∧ y.testBit i = true) ∧
    (∃ j, x.testBit (P + j) = true ∧ y.testBit (P + j) = true) := by
  unfold conf confV at h
  cases hb1 : Nat.beq (Nat.mod (Nat.land x y) P60) 0
  · cases hb2 : Nat.beq (Nat.shiftRight (Nat.land x y) P) 0
    · have n1 : (x &&& y) % 2 ^ P ≠ 0 := by rw [← hP60_def]; exact Nat.ne_of_beq_eq_false hb1
      have n2 : (x &&& y) >>> P ≠ 0 := Nat.ne_of_beq_eq_false hb2
      obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero n1
      obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero n2
      rw [Nat.testBit_mod_two_pow, Nat.testBit_land] at hi
      rw [Nat.testBit_shiftRight, Nat.testBit_land] at hj
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi hj
      exact ⟨⟨i, hi.1, hi.2.1, hi.2.2⟩, ⟨j, hj.1, hj.2⟩⟩
    · rw [hb1, hb2] at h; exact Bool.noConfusion h
  · rw [hb1] at h; exact Bool.noConfusion h

def allNot (x : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun y _ ih => Bool.rec ih false (conf x y)) l

theorem allNot_true (x : ℕ) : ∀ l : List ℕ, (∀ y ∈ l, conf x y = false) → allNot x l = true := by
  intro l; induction l with
  | nil => intro _; rfl
  | cons y tl ih =>
    intro h
    change Bool.rec (motive := fun _ => Bool) (allNot x tl) false (conf x y) = true
    rw [h y List.mem_cons_self]
    exact ih (fun y' hy' => h y' (List.mem_cons_of_mem _ hy'))

def rSel (s : ℕ) (acc : List ℕ) (ih : List ℕ → Bool) : Bool :=
  Bool.rec (Bool.rec false (ih (s :: acc)) (allNot s acc)) (ih acc) (Nat.beq s 0)

def rGo (nu : ℕ) (ws : List ℕ) : List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun _ => true)
    (fun w _ ih acc => rSel (sg nu w) acc ih) ws

theorem rGo_cons0 (nu w : ℕ) (tl acc : List ℕ) : rGo nu (w :: tl) acc =
    Bool.rec (Bool.rec false (rGo nu tl (sg nu w :: acc)) (allNot (sg nu w) acc)) (rGo nu tl acc)
      (Nat.beq (sg nu w) 0) := rfl

theorem rGo_true (nu : ℕ) : ∀ ws : List ℕ, ws.Nodup → ∀ acc : List ℕ,
    (∀ x ∈ ws, ∀ s ∈ acc, conf (sg nu x) s = false) →
    (∀ x ∈ ws, ∀ y ∈ ws, x ≠ y → conf (sg nu x) (sg nu y) = false) → rGo nu ws acc = true := by
  intro ws; induction ws with
  | nil => intro _ _ _ _; rfl
  | cons w tl ih =>
    intro hn acc h1 h2
    have hw : w ∉ tl := (List.nodup_cons.mp hn).1
    have hn' := (List.nodup_cons.mp hn).2
    have h2' : ∀ x ∈ tl, ∀ y ∈ tl, x ≠ y → conf (sg nu x) (sg nu y) = false :=
      fun x hx y hy => h2 x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    rw [rGo_cons0]
    cases Nat.beq (sg nu w) 0
    · have ha : allNot (sg nu w) acc = true := allNot_true _ acc (fun y hy => h1 w List.mem_cons_self y hy)
      rw [ha]
      show rGo nu tl (sg nu w :: acc) = true
      apply ih hn' _ _ h2'
      intro x hx s hs
      rcases List.mem_cons.mp hs with e | hs'
      · rw [e]; exact h2 x (List.mem_cons_of_mem _ hx) w List.mem_cons_self (fun he => hw (he ▸ hx))
      · exact h1 x (List.mem_cons_of_mem _ hx) s hs'
    · show rGo nu tl acc = true
      exact ih hn' acc (fun x hx s hs => h1 x (List.mem_cons_of_mem _ hx) s hs) h2'

def rTest (ws : List ℕ) : Bool := rGo (Nat.xor M60 (twos ws)) ws []

theorem rTest_eq (ws : List ℕ) : rTest ws = rGo (M60 ^^^ twos ws) ws [] := rfl

theorem uniq_owner {ws : List ℕ} {o : ℕ → ℕ}
    (ho1 : ∀ r, r < P → o r ∈ ws.toFinset ∧ (o r).testBit r = true ∧ (o r).testBit (P + r) = false)
    {x r : ℕ} (hx : x ∈ ws) (hr : r < P)
    (hu : ((nsep0 x) &&& (M60 ^^^ twos ws)).testBit r = true) : o r = x := by
  rw [Nat.testBit_land, Nat.testBit_xor, testBit_M60, Bool.and_eq_true] at hu
  have hd : decide (r < P) = true := by simp [hr]
  rw [hd] at hu
  have htw : (twos ws).testBit r = false := by
    have h2 := hu.2; cases hb : (twos ws).testBit r
    · rfl
    · rw [hb] at h2; exact Bool.noConfusion h2
  obtain ⟨hm, ht, hf⟩ := ho1 r hr
  have hso : (nsep0 (o r)).testBit r = true := by rw [testBit_nsep0, hd, ht, hf]; rfl
  exact (twosGo_spec ws 0 0 r htw).2.2 (o r) (List.mem_toFinset.mp hm) x hx hso hu.1

theorem rTest_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (h : live bopP uopP M60 k ws.toFinset)
    (hc : ws.length = k + 1) (hcons : ∀ w ∈ ws, Cons w) : rTest ws = true := by
  obtain ⟨o, ho1, ho2⟩ := tight_owner k ws.toFinset h (by rw [List.toFinset_card_of_nodup hn, hc])
    (fun w hw => hcons w (List.mem_toFinset.mp hw))
  rw [rTest_eq]
  apply rGo_true _ ws hn [] (fun _ _ s hs => absurd hs List.not_mem_nil)
  intro x hx y hy hxy
  cases hcf : conf (sg (M60 ^^^ twos ws) x) (sg (M60 ^^^ twos ws) y)
  · rfl
  · exfalso
    obtain ⟨⟨i, hi, hxi, hyi⟩, ⟨j, hxj, hyj⟩⟩ := conf_true hcf
    obtain ⟨r1, hr1, hrow1, hu1⟩ := sg_low hi hxi
    obtain ⟨r2, hr2, hrow2, hu2⟩ := sg_low hi hyi
    obtain ⟨r3, hr3, hcol3, hu3⟩ := sg_high hxj
    obtain ⟨r4, hr4, hcol4, hu4⟩ := sg_high hyj
    have ox1 := uniq_owner ho1 hx hr1 hu1
    have oy2 := uniq_owner ho1 hy hr2 hu2
    have ox3 := uniq_owner ho1 hx hr3 hu3
    have oy4 := uniq_owner ho1 hy hr4 hu4
    have hPv' := hPv
    have hq : r1 / 11 * 11 + r3 % 11 < P := by omega
    have e1 := ho2 r1 r3 (r1 / 11 * 11 + r3 % 11) hr1 hr3 hq (by omega) (by omega) (ox1.trans ox3.symm)
    have e2 := ho2 r2 r4 (r1 / 11 * 11 + r3 % 11) hr2 hr4 hq (by omega) (by omega) (oy2.trans oy4.symm)
    exact hxy (ox1.symm.trans (e1.symm.trans (e2.trans oy2)))

def tOK (k : ℕ) (c : List ℕ) : Bool := Bool.rec true (rTest c) (Nat.beq (len c) (Nat.succ k))
def gnext (k : ℕ) (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false (next c) (tOK k c)

def noptG1 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    reach1
    (fun k ih ws => stepF (Nat.succ k) (gnext (Nat.succ k) ih) ws)

def noptG : ℕ → List ℕ → Bool
  | 0, ws => isGoal ws
  | k + 1, ws => noptG1 k ws

theorem gnext_true {k : ℕ} {next : List ℕ → Bool} {c : List ℕ} (h : gnext k next c = true) : next c = true := by
  unfold gnext at h
  cases ht : tOK k c
  · rw [ht] at h; exact Bool.noConfusion h
  · rw [ht] at h; exact h

theorem noptG_complete : ∀ k (ws : List ℕ), ws.Nodup → live bopP uopP M60 k ws.toFinset →
    (∀ w ∈ ws, Cons w) → noptG k ws = true := by
  intro k; induction k with
  | zero => intro ws hn h _; simp [noptG, isGoal_eq, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact fun ws hn h _ => reach1_complete hn h
    | succ k =>
      intro ws hn h hcs
      change stepF (k + 1) (gnext (k + 1) (noptG (k + 1))) ws = true
      rw [stepF_eq, Bool.or_eq_true]
      by_cases hg : ws = [M60]
      · left; simp [hg]
      · right; rw [List.any_eq_true]
        obtain ⟨c, hc, hnc, hlc, hQ⟩ := step_kidsL hn h hg
        have hcc : ∀ w ∈ c, Cons w := hQ Cons hcs (fun a b ha hb z hz => cons_bop ha hb hz)
        refine ⟨c, hc, ?_⟩
        have h1 := ih c hnc hlc hcc
        unfold gnext tOK
        rw [h1]
        cases hb : Nat.beq (len c) (Nat.succ (k + 1))
        · rfl
        · have hlen : c.length = k + 1 + 1 := by rw [← len_eq]; exact Nat.eq_of_beq_eq_true hb
          rw [rTest_of_live hnc hlc hlen hcc]

theorem expand_refuteG (k : ℕ) (L : List (List ℕ))
    (h1 : L.all (fun ws => !(ws == [M60])) = true)
    (h2 : (expand (k + 1) L).all (fun c => !gnext (k + 1) (noptG (k + 1)) c) = true) :
    L.all (fun ws => !noptG (k + 2) ws) = true := by
  rw [List.all_eq_true]; intro ws hws
  change !stepF (k + 1) (gnext (k + 1) (noptG (k + 1))) ws = true
  rw [stepF_eq]
  have hng : (ws == [M60]) = false := by simpa using List.all_eq_true.mp h1 ws hws
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL (k + 1) ws).any (gnext (k + 1) (noptG (k + 1)))
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ expand (k + 1) L := List.mem_flatMap.mpr ⟨ws, hws, hc⟩
    have h3 := List.all_eq_true.mp h2 c hm
    rw [hnc] at h3; exact Bool.noConfusion h3

theorem guard_all (k : ℕ) (L : List (List ℕ)) (h : L.all (fun c => !noptG k c) = true) :
    L.all (fun c => !gnext k (noptG k) c) = true := by
  rw [List.all_eq_true] at h ⊢
  intro c hc
  have h3 := h c hc
  cases hg : gnext k (noptG k) c
  · rfl
  · rw [gnext_true hg] at h3; exact Bool.noConfusion h3

theorem refute_filter (k : ℕ) (L : List (List ℕ))
    (h : (L.filter (tOK k)).all (fun c => !noptG k c) = true) :
    L.all (fun c => !gnext k (noptG k) c) = true := by
  rw [List.all_eq_true] at h ⊢
  intro c hc
  cases ht : tOK k c
  · unfold gnext; rw [ht]; rfl
  · have h3 := h c (List.mem_filter.mpr ⟨hc, ht⟩)
    cases hg : gnext k (noptG k) c
    · rfl
    · rw [gnext_true hg] at h3; exact Bool.noConfusion h3

def forceL (l : List ℕ) : (List ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => frc x (fun v => ih (fun l2 => k (v :: l2)))) l

theorem forceL_eq : ∀ (l : List ℕ) (k : List ℕ → Bool), forceL l k = k l := by
  intro l; induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have h0 : forceL (x :: xs) k = frc x (fun v => forceL xs (fun l2 => k (v :: l2))) := rfl
    rw [h0, frc_eq, ih]

theorem unforce_all (k : ℕ) (L : List (List ℕ))
    (h : L.all (fun c => !forceL c (gnext k (noptG k))) = true) :
    L.all (fun c => !gnext k (noptG k) c) = true := by
  rw [List.all_eq_true] at h ⊢
  intro c hc
  have h3 := h c hc
  rw [forceL_eq] at h3; exact h3

end Tight

end FastP

section CircP

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def rows2P : List (Fin 6 × Fin 6) := [(1,3),(1,5),(2,0),(2,2),(2,3),(2,5),(3,2),(3,3),(3,5),(4,5),(5,1),(1,3),(1,5),(2,0),(2,2),(2,3),(2,5),(3,2),(3,3),(3,5),(4,5),(5,1),(1,3),(1,5),(2,0),(2,2),(2,3),(2,5),(3,2),(3,3),(3,5),(4,5),(5,1),(1,3),(1,5),(2,0),(2,2),(2,3),(2,5),(3,2),(3,3),(3,5),(4,5),(5,1),(1,3),(1,5),(2,0),(2,2),(2,3),(2,5),(3,2),(3,3),(3,5),(4,5),(5,1),(1,3),(1,5),(2,0),(2,2),(2,3),(2,5),(3,2),(3,3),(3,5),(4,5),(5,1),(1,3),(1,5),(2,0),(2,2),(2,3),(2,5),(3,2),(3,3),(3,5),(4,5),(5,1),(1,3),(1,5),(2,0),(2,2),(2,3),(2,5),(3,2),(3,3),(3,5),(4,5),(5,1),(1,3),(1,5),(2,0),(2,2),(2,3),(2,5),(3,2),(3,3),(3,5),(4,5),(5,1),(1,3),(1,5),(2,0),(2,2),(2,3),(2,5),(3,2),(3,3),(3,5),(4,5),(5,1),(1,3),(1,5),(2,0),(2,2),(2,3),(2,5),(3,2),(3,3),(3,5),(4,5),(5,1),(1,3),(1,5),(2,0),(2,2),(2,3),(2,5),(3,2),(3,3),(3,5),(4,5),(5,1),(1,3),(1,5),(2,0),(2,2),(2,3),(2,5),(3,2),(3,3),(3,5),(4,5),(5,1),(1,3),(1,5),(2,0),(2,2),(2,3),(2,5),(3,2),(3,3),(3,5),(4,5),(5,1),(1,3),(1,5),(2,0),(2,2),(2,3),(2,5),(3,2),(3,3),(3,5),(4,5),(5,1),(1,3),(1,5),(2,0),(2,2),(2,3),(2,5),(3,2),(3,3),(3,5),(4,5),(5,1),(1,3),(1,5),(2,0),(2,2),(2,3),(2,5),(3,2),(3,3),(3,5),(4,5),(5,1),(1,3),(1,5),(2,0),(2,2),(2,3),(2,5),(3,2),(3,3),(3,5),(4,5),(5,1),(1,3),(1,5),(2,0),(2,2),(2,3),(2,5),(3,2),(3,3),(3,5),(4,5),(5,1),(1,3),(1,5),(2,0),(2,2),(2,3),(2,5),(3,2),(3,3),(3,5),(4,5),(5,1),(1,3),(1,5),(2,0),(2,2),(2,3),(2,5),(3,2),(3,3),(3,5),(4,5),(5,1),(1,3),(1,5),(2,0),(2,2),(2,3),(2,5),(3,2),(3,3),(3,5),(4,5),(5,1),(1,3),(1,5),(2,0),(2,2),(2,3),(2,5),(3,2),(3,3),(3,5),(4,5),(5,1),(1,3),(1,5),(2,0),(2,2),(2,3),(2,5),(3,2),(3,3),(3,5),(4,5),(5,1),(1,3),(1,5),(2,0),(2,2),(2,3),(2,5),(3,2),(3,3),(3,5),(4,5),(5,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(5,0),(5,0),(5,0),(5,0),(5,0),(5,0),(5,0),(5,0),(5,0),(5,0),(5,0),(5,2),(5,2),(5,2),(5,2),(5,2),(5,2),(5,2),(5,2),(5,2),(5,2),(5,2),(5,3),(5,3),(5,3),(5,3),(5,3),(5,3),(5,3),(5,3),(5,3),(5,3),(5,3),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,5),(5,5),(5,5),(5,5),(5,5),(5,5),(5,5),(5,5),(5,5),(5,5),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X2P : List (List Bool) := rows2P.map oneRow

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_lt2P {W : List (List Bool)} (hN : W.length = 2 * P) (i r : ℕ) (hr : 2 * P ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x &&& M2 = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x ||| M2 = M2 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 ∧
  (NT = false → g.op ≠ GateOp.not)

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < 2 * P → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (2 * P ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

def inAvail (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M2 ∨ x ∈ av

theorem gate_stepP {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (av : Finset ℕ) (hinv : ∀ i, inAvail av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvail av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopP a b) ∨
        (∃ a ∈ av, z ∈ uopP a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen, hnt_g⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen hnt_g
  have hi := beh_lt2P hN
  have hmk : ∀ r, 2 * P ≤ r → M2.testBit r = false := fun r hr => by rw [testBit_M2]; simp; omega
  have hmk' : ∀ r, r < 2 * P → M2.testBit r = true := fun r hr => by rw [testBit_M2]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_M2 (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_M2 (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_M2 (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_M2 (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr, hi j r hr]⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem to_buildP (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = 2 * P →
      (∀ i, inAvail av (beh W i)) → ∀ o, beh (stepAll gs W) o = M60 →
      build bopP uopP M60 gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 hM60_proper.1
    · exact absurd h1 hM60_proper.2
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepP hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = 2 * P := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvail av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

def INP2P : List ℕ := [0x1ffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000,0x1ffffffffffe000000000000000000300600c0180300600c0180300600c0180300600c0180300600c0180300600c01803,0x7ffffe00000000000000000000000000003c0780f01e03c0780f01e03c0780f01e03c0780f01e03c0780f01e03c0780f01e03c,0xffffffff8000000000000000000000000000000001c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0,0x7fffffffffffff00000000000000000000000000000000000000000200400801002004008010020040080100200400801002004008010020040080100200,0x3fffffffffffff8000000000000000000000000000000000000000000000000000000400801002004008010020040080100200400801002004008010020040080100200400,0x3ff800000000007ff000003ff80000000000000ffe00000000000003ff804008010020040080100200400801002004008010020040080100200400801002004,0x3ff800001ffc00000ffe000007ff00000000000001ffc00400801002004008010020040080100200400801002004008010020040080100200400,0x1ffc00000001ffc0000000000000000000003ff80000000000000ffe00000048090120240480901202404809012024048090120240480901202404809012024048,0xffe00000000ffe000000000000000000000000000000000000007ff00000000091122244488911222444889112224448891122244488911222444889112224448891,0x7ff000000007ff00000000000ffe000007ff001ffc00000000003ff80000000000000000000000000000000000000000000000000000000000000000000000000000000,0x3ff80000000000000000000000000000000000000000000000001ffc0000000000000322644c8991322644c8991322644c8991322644c8991322644c8991322644c8991322]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (11 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (11 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 11 then disjPair l else true)
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot

lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 12 := by decide +kernel
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
lemma hINP2P_cov : (List.range 12).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (rows2P.map (fun p => (2696075776 : ℕ).testBit (6 * p.1.val + p.2.val))) = M60 := by decide +kernel

set_option maxRecDepth 100000 in
lemma hINPc : INP2P.all consB = true := by decide +kernel
def R1 : List (List ℕ) := expand 10 ROOTS
lemma ng0 : ROOTS.all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p0_w : {_u : Unit // ((R1.drop 0).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨(), by decide +kernel⟩
lemma p0 : ((R1.drop 0).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p0_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p1_w : {_u : Unit // ((R1.drop 1).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p0_w.1, by decide +kernel⟩
lemma p1 : ((R1.drop 1).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p1_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p2_w : {_u : Unit // ((R1.drop 2).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p1_w.1, by decide +kernel⟩
lemma p2 : ((R1.drop 2).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p2_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p3_w : {_u : Unit // ((R1.drop 3).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p2_w.1, by decide +kernel⟩
lemma p3 : ((R1.drop 3).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p3_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p4_w : {_u : Unit // ((R1.drop 4).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p3_w.1, by decide +kernel⟩
lemma p4 : ((R1.drop 4).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p4_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p5_w : {_u : Unit // ((R1.drop 5).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p4_w.1, by decide +kernel⟩
lemma p5 : ((R1.drop 5).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p5_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p6_w : {_u : Unit // ((R1.drop 6).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p5_w.1, by decide +kernel⟩
lemma p6 : ((R1.drop 6).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p6_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p7_w : {_u : Unit // ((R1.drop 7).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p6_w.1, by decide +kernel⟩
lemma p7 : ((R1.drop 7).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p7_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p8_w : {_u : Unit // ((R1.drop 8).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p7_w.1, by decide +kernel⟩
lemma p8 : ((R1.drop 8).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p8_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p9_w : {_u : Unit // ((R1.drop 9).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p8_w.1, by decide +kernel⟩
lemma p9 : ((R1.drop 9).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p9_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p10_w : {_u : Unit // ((R1.drop 10).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p9_w.1, by decide +kernel⟩
lemma p10 : ((R1.drop 10).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p10_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p11_w : {_u : Unit // ((R1.drop 11).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p10_w.1, by decide +kernel⟩
lemma p11 : ((R1.drop 11).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p11_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p12_w : {_u : Unit // ((R1.drop 12).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p11_w.1, by decide +kernel⟩
lemma p12 : ((R1.drop 12).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p12_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p13_w : {_u : Unit // ((R1.drop 13).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p12_w.1, by decide +kernel⟩
lemma p13 : ((R1.drop 13).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p13_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p14_w : {_u : Unit // ((R1.drop 14).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p13_w.1, by decide +kernel⟩
lemma p14 : ((R1.drop 14).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p14_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p15_w : {_u : Unit // ((R1.drop 15).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p14_w.1, by decide +kernel⟩
lemma p15 : ((R1.drop 15).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p15_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p16_w : {_u : Unit // ((R1.drop 16).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p15_w.1, by decide +kernel⟩
lemma p16 : ((R1.drop 16).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p16_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p17_w : {_u : Unit // ((R1.drop 17).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p16_w.1, by decide +kernel⟩
lemma p17 : ((R1.drop 17).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p17_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p18_w : {_u : Unit // ((R1.drop 18).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p17_w.1, by decide +kernel⟩
lemma p18 : ((R1.drop 18).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p18_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p19_w : {_u : Unit // ((R1.drop 19).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p18_w.1, by decide +kernel⟩
lemma p19 : ((R1.drop 19).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p19_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p20_w : {_u : Unit // ((R1.drop 20).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p19_w.1, by decide +kernel⟩
lemma p20 : ((R1.drop 20).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p20_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p21_w : {_u : Unit // ((R1.drop 21).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p20_w.1, by decide +kernel⟩
lemma p21 : ((R1.drop 21).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p21_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p22_w : {_u : Unit // ((R1.drop 22).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p21_w.1, by decide +kernel⟩
lemma p22 : ((R1.drop 22).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p22_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p23_w : {_u : Unit // ((R1.drop 23).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p22_w.1, by decide +kernel⟩
lemma p23 : ((R1.drop 23).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p23_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p24_w : {_u : Unit // ((R1.drop 24).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p23_w.1, by decide +kernel⟩
lemma p24 : ((R1.drop 24).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p24_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p25_w : {_u : Unit // ((R1.drop 25).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p24_w.1, by decide +kernel⟩
lemma p25 : ((R1.drop 25).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p25_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p26_w : {_u : Unit // ((R1.drop 26).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p25_w.1, by decide +kernel⟩
lemma p26 : ((R1.drop 26).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p26_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p27_w : {_u : Unit // ((R1.drop 27).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p26_w.1, by decide +kernel⟩
lemma p27 : ((R1.drop 27).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p27_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p28_w : {_u : Unit // ((R1.drop 28).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p27_w.1, by decide +kernel⟩
lemma p28 : ((R1.drop 28).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p28_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p29_w : {_u : Unit // ((R1.drop 29).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p28_w.1, by decide +kernel⟩
lemma p29 : ((R1.drop 29).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p29_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p30_w : {_u : Unit // ((R1.drop 30).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p29_w.1, by decide +kernel⟩
lemma p30 : ((R1.drop 30).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p30_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p31_w : {_u : Unit // ((R1.drop 31).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p30_w.1, by decide +kernel⟩
lemma p31 : ((R1.drop 31).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p31_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p32_w : {_u : Unit // ((R1.drop 32).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p31_w.1, by decide +kernel⟩
lemma p32 : ((R1.drop 32).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p32_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p33_w : {_u : Unit // ((R1.drop 33).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p32_w.1, by decide +kernel⟩
lemma p33 : ((R1.drop 33).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p33_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p34_w : {_u : Unit // ((R1.drop 34).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p33_w.1, by decide +kernel⟩
lemma p34 : ((R1.drop 34).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p34_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p35_w : {_u : Unit // ((R1.drop 35).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p34_w.1, by decide +kernel⟩
lemma p35 : ((R1.drop 35).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p35_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p36_w : {_u : Unit // ((R1.drop 36).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p35_w.1, by decide +kernel⟩
lemma p36 : ((R1.drop 36).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p36_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p37_w : {_u : Unit // ((R1.drop 37).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p36_w.1, by decide +kernel⟩
lemma p37 : ((R1.drop 37).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p37_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p38_w : {_u : Unit // ((R1.drop 38).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p37_w.1, by decide +kernel⟩
lemma p38 : ((R1.drop 38).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p38_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p39_w : {_u : Unit // ((R1.drop 39).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p38_w.1, by decide +kernel⟩
lemma p39 : ((R1.drop 39).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p39_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p40_w : {_u : Unit // ((R1.drop 40).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p39_w.1, by decide +kernel⟩
lemma p40 : ((R1.drop 40).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p40_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p41_w : {_u : Unit // ((R1.drop 41).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p40_w.1, by decide +kernel⟩
lemma p41 : ((R1.drop 41).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p41_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p42_w : {_u : Unit // ((R1.drop 42).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p41_w.1, by decide +kernel⟩
lemma p42 : ((R1.drop 42).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p42_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p43_w : {_u : Unit // ((R1.drop 43).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p42_w.1, by decide +kernel⟩
lemma p43 : ((R1.drop 43).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p43_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p44_w : {_u : Unit // ((R1.drop 44).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p43_w.1, by decide +kernel⟩
lemma p44 : ((R1.drop 44).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p44_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p45_w : {_u : Unit // ((R1.drop 45).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p44_w.1, by decide +kernel⟩
lemma p45 : ((R1.drop 45).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p45_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p46_w : {_u : Unit // ((R1.drop 46).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p45_w.1, by decide +kernel⟩
lemma p46 : ((R1.drop 46).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p46_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p47_w : {_u : Unit // ((R1.drop 47).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p46_w.1, by decide +kernel⟩
lemma p47 : ((R1.drop 47).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p47_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p48_w : {_u : Unit // ((R1.drop 48).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p47_w.1, by decide +kernel⟩
lemma p48 : ((R1.drop 48).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p48_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p49_w : {_u : Unit // ((R1.drop 49).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p48_w.1, by decide +kernel⟩
lemma p49 : ((R1.drop 49).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p49_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p50_w : {_u : Unit // ((R1.drop 50).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p49_w.1, by decide +kernel⟩
lemma p50 : ((R1.drop 50).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p50_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p51_w : {_u : Unit // ((R1.drop 51).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p50_w.1, by decide +kernel⟩
lemma p51 : ((R1.drop 51).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p51_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p52_w : {_u : Unit // ((R1.drop 52).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p51_w.1, by decide +kernel⟩
lemma p52 : ((R1.drop 52).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p52_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p53_w : {_u : Unit // ((R1.drop 53).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p52_w.1, by decide +kernel⟩
lemma p53 : ((R1.drop 53).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p53_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p54_w : {_u : Unit // ((R1.drop 54).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p53_w.1, by decide +kernel⟩
lemma p54 : ((R1.drop 54).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p54_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p55_w : {_u : Unit // ((R1.drop 55).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p54_w.1, by decide +kernel⟩
lemma p55 : ((R1.drop 55).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p55_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p56_w : {_u : Unit // ((R1.drop 56).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p55_w.1, by decide +kernel⟩
lemma p56 : ((R1.drop 56).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p56_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p57_w : {_u : Unit // ((R1.drop 57).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p56_w.1, by decide +kernel⟩
lemma p57 : ((R1.drop 57).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p57_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p58_w : {_u : Unit // ((R1.drop 58).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p57_w.1, by decide +kernel⟩
lemma p58 : ((R1.drop 58).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p58_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p59_w : {_u : Unit // ((R1.drop 59).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p58_w.1, by decide +kernel⟩
lemma p59 : ((R1.drop 59).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p59_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p60_w : {_u : Unit // ((R1.drop 60).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p59_w.1, by decide +kernel⟩
lemma p60 : ((R1.drop 60).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p60_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p61_w : {_u : Unit // ((R1.drop 61).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p60_w.1, by decide +kernel⟩
lemma p61 : ((R1.drop 61).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p61_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p62_w : {_u : Unit // ((R1.drop 62).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p61_w.1, by decide +kernel⟩
lemma p62 : ((R1.drop 62).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p62_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p63_w : {_u : Unit // ((R1.drop 63).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p62_w.1, by decide +kernel⟩
lemma p63 : ((R1.drop 63).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p63_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p64_w : {_u : Unit // ((R1.drop 64).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p63_w.1, by decide +kernel⟩
lemma p64 : ((R1.drop 64).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p64_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p65_w : {_u : Unit // ((R1.drop 65).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p64_w.1, by decide +kernel⟩
lemma p65 : ((R1.drop 65).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p65_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p66_w : {_u : Unit // ((R1.drop 66).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p65_w.1, by decide +kernel⟩
lemma p66 : ((R1.drop 66).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p66_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p67_w : {_u : Unit // ((R1.drop 67).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p66_w.1, by decide +kernel⟩
lemma p67 : ((R1.drop 67).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p67_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p68_w : {_u : Unit // ((R1.drop 68).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p67_w.1, by decide +kernel⟩
lemma p68 : ((R1.drop 68).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p68_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p69_w : {_u : Unit // ((R1.drop 69).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p68_w.1, by decide +kernel⟩
lemma p69 : ((R1.drop 69).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p69_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p70_w : {_u : Unit // ((R1.drop 70).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p69_w.1, by decide +kernel⟩
lemma p70 : ((R1.drop 70).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p70_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p71_w : {_u : Unit // ((R1.drop 71).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p70_w.1, by decide +kernel⟩
lemma p71 : ((R1.drop 71).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p71_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p72_w : {_u : Unit // ((R1.drop 72).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p71_w.1, by decide +kernel⟩
lemma p72 : ((R1.drop 72).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p72_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p73_w : {_u : Unit // ((R1.drop 73).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p72_w.1, by decide +kernel⟩
lemma p73 : ((R1.drop 73).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p73_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p74_w : {_u : Unit // ((R1.drop 74).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p73_w.1, by decide +kernel⟩
lemma p74 : ((R1.drop 74).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p74_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p75_w : {_u : Unit // ((R1.drop 75).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p74_w.1, by decide +kernel⟩
lemma p75 : ((R1.drop 75).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p75_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p76_w : {_u : Unit // ((R1.drop 76).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p75_w.1, by decide +kernel⟩
lemma p76 : ((R1.drop 76).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p76_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p77_w : {_u : Unit // ((R1.drop 77).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p76_w.1, by decide +kernel⟩
lemma p77 : ((R1.drop 77).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p77_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p78_w : {_u : Unit // ((R1.drop 78).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p77_w.1, by decide +kernel⟩
lemma p78 : ((R1.drop 78).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p78_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p79_w : {_u : Unit // ((R1.drop 79).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p78_w.1, by decide +kernel⟩
lemma p79 : ((R1.drop 79).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p79_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p80_w : {_u : Unit // ((R1.drop 80).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p79_w.1, by decide +kernel⟩
lemma p80 : ((R1.drop 80).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p80_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p81_w : {_u : Unit // ((R1.drop 81).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p80_w.1, by decide +kernel⟩
lemma p81 : ((R1.drop 81).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p81_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p82_w : {_u : Unit // ((R1.drop 82).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p81_w.1, by decide +kernel⟩
lemma p82 : ((R1.drop 82).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p82_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p83_w : {_u : Unit // ((R1.drop 83).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p82_w.1, by decide +kernel⟩
lemma p83 : ((R1.drop 83).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p83_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p84_w : {_u : Unit // ((R1.drop 84).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p83_w.1, by decide +kernel⟩
lemma p84 : ((R1.drop 84).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p84_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p85_w : {_u : Unit // ((R1.drop 85).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p84_w.1, by decide +kernel⟩
lemma p85 : ((R1.drop 85).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p85_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p86_w : {_u : Unit // ((R1.drop 86).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p85_w.1, by decide +kernel⟩
lemma p86 : ((R1.drop 86).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p86_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p87_w : {_u : Unit // ((R1.drop 87).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p86_w.1, by decide +kernel⟩
lemma p87 : ((R1.drop 87).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p87_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p88_w : {_u : Unit // ((R1.drop 88).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p87_w.1, by decide +kernel⟩
lemma p88 : ((R1.drop 88).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p88_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p89_w : {_u : Unit // ((R1.drop 89).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p88_w.1, by decide +kernel⟩
lemma p89 : ((R1.drop 89).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p89_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p90_w : {_u : Unit // ((R1.drop 90).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p89_w.1, by decide +kernel⟩
lemma p90 : ((R1.drop 90).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p90_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p91_w : {_u : Unit // ((R1.drop 91).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p90_w.1, by decide +kernel⟩
lemma p91 : ((R1.drop 91).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p91_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p92_w : {_u : Unit // ((R1.drop 92).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p91_w.1, by decide +kernel⟩
lemma p92 : ((R1.drop 92).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p92_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p93_w : {_u : Unit // ((R1.drop 93).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p92_w.1, by decide +kernel⟩
lemma p93 : ((R1.drop 93).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p93_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p94_w : {_u : Unit // ((R1.drop 94).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p93_w.1, by decide +kernel⟩
lemma p94 : ((R1.drop 94).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p94_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p95_w : {_u : Unit // ((R1.drop 95).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p94_w.1, by decide +kernel⟩
lemma p95 : ((R1.drop 95).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p95_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p96_w : {_u : Unit // ((R1.drop 96).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p95_w.1, by decide +kernel⟩
lemma p96 : ((R1.drop 96).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p96_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p97_w : {_u : Unit // ((R1.drop 97).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p96_w.1, by decide +kernel⟩
lemma p97 : ((R1.drop 97).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p97_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p98_w : {_u : Unit // ((R1.drop 98).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p97_w.1, by decide +kernel⟩
lemma p98 : ((R1.drop 98).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p98_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p99_w : {_u : Unit // ((R1.drop 99).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p98_w.1, by decide +kernel⟩
lemma p99 : ((R1.drop 99).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p99_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p100_w : {_u : Unit // ((R1.drop 100).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p99_w.1, by decide +kernel⟩
lemma p100 : ((R1.drop 100).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p100_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p101_w : {_u : Unit // ((R1.drop 101).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p100_w.1, by decide +kernel⟩
lemma p101 : ((R1.drop 101).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p101_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p102_w : {_u : Unit // ((R1.drop 102).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p101_w.1, by decide +kernel⟩
lemma p102 : ((R1.drop 102).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p102_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p103_w : {_u : Unit // ((R1.drop 103).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p102_w.1, by decide +kernel⟩
lemma p103 : ((R1.drop 103).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p103_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p104_w : {_u : Unit // ((R1.drop 104).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p103_w.1, by decide +kernel⟩
lemma p104 : ((R1.drop 104).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p104_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p105_w : {_u : Unit // ((R1.drop 105).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p104_w.1, by decide +kernel⟩
lemma p105 : ((R1.drop 105).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p105_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p106_w : {_u : Unit // ((R1.drop 106).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p105_w.1, by decide +kernel⟩
lemma p106 : ((R1.drop 106).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p106_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p107_w : {_u : Unit // ((R1.drop 107).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p106_w.1, by decide +kernel⟩
lemma p107 : ((R1.drop 107).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p107_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p108_w : {_u : Unit // ((R1.drop 108).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p107_w.1, by decide +kernel⟩
lemma p108 : ((R1.drop 108).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p108_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p109_w : {_u : Unit // ((R1.drop 109).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p108_w.1, by decide +kernel⟩
lemma p109 : ((R1.drop 109).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p109_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p110_w : {_u : Unit // ((R1.drop 110).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p109_w.1, by decide +kernel⟩
lemma p110 : ((R1.drop 110).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p110_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p111_w : {_u : Unit // ((R1.drop 111).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p110_w.1, by decide +kernel⟩
lemma p111 : ((R1.drop 111).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p111_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p112_w : {_u : Unit // ((R1.drop 112).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p111_w.1, by decide +kernel⟩
lemma p112 : ((R1.drop 112).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p112_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p113_w : {_u : Unit // ((R1.drop 113).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p112_w.1, by decide +kernel⟩
lemma p113 : ((R1.drop 113).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p113_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p114_w : {_u : Unit // ((R1.drop 114).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p113_w.1, by decide +kernel⟩
lemma p114 : ((R1.drop 114).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p114_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p115_w : {_u : Unit // ((R1.drop 115).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p114_w.1, by decide +kernel⟩
lemma p115 : ((R1.drop 115).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p115_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p116_w : {_u : Unit // ((R1.drop 116).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p115_w.1, by decide +kernel⟩
lemma p116 : ((R1.drop 116).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p116_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p117_w : {_u : Unit // ((R1.drop 117).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p116_w.1, by decide +kernel⟩
lemma p117 : ((R1.drop 117).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p117_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p118_w : {_u : Unit // ((R1.drop 118).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p117_w.1, by decide +kernel⟩
lemma p118 : ((R1.drop 118).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p118_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p119_w : {_u : Unit // ((R1.drop 119).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p118_w.1, by decide +kernel⟩
lemma p119 : ((R1.drop 119).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p119_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p120_w : {_u : Unit // ((R1.drop 120).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p119_w.1, by decide +kernel⟩
lemma p120 : ((R1.drop 120).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p120_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p121_w : {_u : Unit // ((R1.drop 121).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p120_w.1, by decide +kernel⟩
lemma p121 : ((R1.drop 121).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p121_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p122_w : {_u : Unit // ((R1.drop 122).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p121_w.1, by decide +kernel⟩
lemma p122 : ((R1.drop 122).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p122_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p123_w : {_u : Unit // ((R1.drop 123).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p122_w.1, by decide +kernel⟩
lemma p123 : ((R1.drop 123).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p123_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p124_w : {_u : Unit // ((R1.drop 124).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p123_w.1, by decide +kernel⟩
lemma p124 : ((R1.drop 124).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p124_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p125_w : {_u : Unit // ((R1.drop 125).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p124_w.1, by decide +kernel⟩
lemma p125 : ((R1.drop 125).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p125_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p126_w : {_u : Unit // ((R1.drop 126).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p125_w.1, by decide +kernel⟩
lemma p126 : ((R1.drop 126).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p126_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p127_w : {_u : Unit // ((R1.drop 127).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p126_w.1, by decide +kernel⟩
lemma p127 : ((R1.drop 127).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p127_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p128_w : {_u : Unit // ((R1.drop 128).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p127_w.1, by decide +kernel⟩
lemma p128 : ((R1.drop 128).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p128_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p129_w : {_u : Unit // ((R1.drop 129).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p128_w.1, by decide +kernel⟩
lemma p129 : ((R1.drop 129).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p129_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p130_w : {_u : Unit // ((R1.drop 130).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p129_w.1, by decide +kernel⟩
lemma p130 : ((R1.drop 130).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p130_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p131_w : {_u : Unit // ((R1.drop 131).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p130_w.1, by decide +kernel⟩
lemma p131 : ((R1.drop 131).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p131_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p132_w : {_u : Unit // ((R1.drop 132).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p131_w.1, by decide +kernel⟩
lemma p132 : ((R1.drop 132).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p132_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p133_w : {_u : Unit // ((R1.drop 133).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p132_w.1, by decide +kernel⟩
lemma p133 : ((R1.drop 133).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p133_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p134_w : {_u : Unit // ((R1.drop 134).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p133_w.1, by decide +kernel⟩
lemma p134 : ((R1.drop 134).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p134_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p135_w : {_u : Unit // ((R1.drop 135).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p134_w.1, by decide +kernel⟩
lemma p135 : ((R1.drop 135).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p135_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p136_w : {_u : Unit // ((R1.drop 136).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p135_w.1, by decide +kernel⟩
lemma p136 : ((R1.drop 136).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p136_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p137_w : {_u : Unit // ((R1.drop 137).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p136_w.1, by decide +kernel⟩
lemma p137 : ((R1.drop 137).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p137_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p138_w : {_u : Unit // ((R1.drop 138).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p137_w.1, by decide +kernel⟩
lemma p138 : ((R1.drop 138).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p138_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p139_w : {_u : Unit // ((R1.drop 139).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p138_w.1, by decide +kernel⟩
lemma p139 : ((R1.drop 139).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p139_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p140_w : {_u : Unit // ((R1.drop 140).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p139_w.1, by decide +kernel⟩
lemma p140 : ((R1.drop 140).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p140_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p141_w : {_u : Unit // ((R1.drop 141).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p140_w.1, by decide +kernel⟩
lemma p141 : ((R1.drop 141).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p141_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p142_w : {_u : Unit // ((R1.drop 142).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p141_w.1, by decide +kernel⟩
lemma p142 : ((R1.drop 142).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p142_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p143_w : {_u : Unit // ((R1.drop 143).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p142_w.1, by decide +kernel⟩
lemma p143 : ((R1.drop 143).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p143_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p144_w : {_u : Unit // ((R1.drop 144).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p143_w.1, by decide +kernel⟩
lemma p144 : ((R1.drop 144).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p144_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p145_w : {_u : Unit // ((R1.drop 145).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p144_w.1, by decide +kernel⟩
lemma p145 : ((R1.drop 145).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p145_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p146_w : {_u : Unit // ((R1.drop 146).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p145_w.1, by decide +kernel⟩
lemma p146 : ((R1.drop 146).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p146_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p147_w : {_u : Unit // ((R1.drop 147).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p146_w.1, by decide +kernel⟩
lemma p147 : ((R1.drop 147).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p147_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p148_w : {_u : Unit // ((R1.drop 148).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p147_w.1, by decide +kernel⟩
lemma p148 : ((R1.drop 148).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p148_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p149_w : {_u : Unit // ((R1.drop 149).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p148_w.1, by decide +kernel⟩
lemma p149 : ((R1.drop 149).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p149_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p150_w : {_u : Unit // ((R1.drop 150).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p149_w.1, by decide +kernel⟩
lemma p150 : ((R1.drop 150).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p150_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p151_w : {_u : Unit // ((R1.drop 151).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p150_w.1, by decide +kernel⟩
lemma p151 : ((R1.drop 151).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p151_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p152_w : {_u : Unit // ((R1.drop 152).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p151_w.1, by decide +kernel⟩
lemma p152 : ((R1.drop 152).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p152_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p153_w : {_u : Unit // ((R1.drop 153).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p152_w.1, by decide +kernel⟩
lemma p153 : ((R1.drop 153).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p153_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p154_w : {_u : Unit // ((R1.drop 154).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p153_w.1, by decide +kernel⟩
lemma p154 : ((R1.drop 154).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p154_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p155_w : {_u : Unit // ((R1.drop 155).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p154_w.1, by decide +kernel⟩
lemma p155 : ((R1.drop 155).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p155_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p156_w : {_u : Unit // ((R1.drop 156).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p155_w.1, by decide +kernel⟩
lemma p156 : ((R1.drop 156).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p156_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p157_w : {_u : Unit // ((R1.drop 157).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p156_w.1, by decide +kernel⟩
lemma p157 : ((R1.drop 157).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p157_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p158_w : {_u : Unit // ((R1.drop 158).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p157_w.1, by decide +kernel⟩
lemma p158 : ((R1.drop 158).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p158_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p159_w : {_u : Unit // ((R1.drop 159).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p158_w.1, by decide +kernel⟩
lemma p159 : ((R1.drop 159).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p159_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p160_w : {_u : Unit // ((R1.drop 160).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p159_w.1, by decide +kernel⟩
lemma p160 : ((R1.drop 160).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p160_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p161_w : {_u : Unit // ((R1.drop 161).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p160_w.1, by decide +kernel⟩
lemma p161 : ((R1.drop 161).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p161_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p162_w : {_u : Unit // ((R1.drop 162).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p161_w.1, by decide +kernel⟩
lemma p162 : ((R1.drop 162).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p162_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p163_w : {_u : Unit // ((R1.drop 163).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p162_w.1, by decide +kernel⟩
lemma p163 : ((R1.drop 163).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p163_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p164_w : {_u : Unit // ((R1.drop 164).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p163_w.1, by decide +kernel⟩
lemma p164 : ((R1.drop 164).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p164_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p165_w : {_u : Unit // ((R1.drop 165).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p164_w.1, by decide +kernel⟩
lemma p165 : ((R1.drop 165).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p165_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p166_w : {_u : Unit // ((R1.drop 166).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p165_w.1, by decide +kernel⟩
lemma p166 : ((R1.drop 166).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p166_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p167_w : {_u : Unit // ((R1.drop 167).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p166_w.1, by decide +kernel⟩
lemma p167 : ((R1.drop 167).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p167_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p168_w : {_u : Unit // ((R1.drop 168).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p167_w.1, by decide +kernel⟩
lemma p168 : ((R1.drop 168).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p168_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p169_w : {_u : Unit // ((R1.drop 169).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p168_w.1, by decide +kernel⟩
lemma p169 : ((R1.drop 169).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p169_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p170_w : {_u : Unit // ((R1.drop 170).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p169_w.1, by decide +kernel⟩
lemma p170 : ((R1.drop 170).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p170_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p171_w : {_u : Unit // ((R1.drop 171).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p170_w.1, by decide +kernel⟩
lemma p171 : ((R1.drop 171).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p171_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p172_w : {_u : Unit // ((R1.drop 172).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p171_w.1, by decide +kernel⟩
lemma p172 : ((R1.drop 172).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p172_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p173_w : {_u : Unit // ((R1.drop 173).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p172_w.1, by decide +kernel⟩
lemma p173 : ((R1.drop 173).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p173_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p174_w : {_u : Unit // ((R1.drop 174).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p173_w.1, by decide +kernel⟩
lemma p174 : ((R1.drop 174).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p174_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p175_w : {_u : Unit // ((R1.drop 175).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p174_w.1, by decide +kernel⟩
lemma p175 : ((R1.drop 175).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p175_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p176_w : {_u : Unit // ((R1.drop 176).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p175_w.1, by decide +kernel⟩
lemma p176 : ((R1.drop 176).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p176_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p177_w : {_u : Unit // ((R1.drop 177).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p176_w.1, by decide +kernel⟩
lemma p177 : ((R1.drop 177).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p177_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p178_w : {_u : Unit // ((R1.drop 178).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p177_w.1, by decide +kernel⟩
lemma p178 : ((R1.drop 178).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p178_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p179_w : {_u : Unit // ((R1.drop 179).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p178_w.1, by decide +kernel⟩
lemma p179 : ((R1.drop 179).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p179_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p180_w : {_u : Unit // ((R1.drop 180).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p179_w.1, by decide +kernel⟩
lemma p180 : ((R1.drop 180).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p180_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p181_w : {_u : Unit // ((R1.drop 181).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p180_w.1, by decide +kernel⟩
lemma p181 : ((R1.drop 181).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p181_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p182_w : {_u : Unit // ((R1.drop 182).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p181_w.1, by decide +kernel⟩
lemma p182 : ((R1.drop 182).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p182_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p183_w : {_u : Unit // ((R1.drop 183).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p182_w.1, by decide +kernel⟩
lemma p183 : ((R1.drop 183).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p183_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p184_w : {_u : Unit // ((R1.drop 184).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p183_w.1, by decide +kernel⟩
lemma p184 : ((R1.drop 184).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p184_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p185_w : {_u : Unit // ((R1.drop 185).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p184_w.1, by decide +kernel⟩
lemma p185 : ((R1.drop 185).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p185_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p186_w : {_u : Unit // ((R1.drop 186).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p185_w.1, by decide +kernel⟩
lemma p186 : ((R1.drop 186).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p186_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p187_w : {_u : Unit // ((R1.drop 187).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p186_w.1, by decide +kernel⟩
lemma p187 : ((R1.drop 187).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p187_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p188_w : {_u : Unit // ((R1.drop 188).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p187_w.1, by decide +kernel⟩
lemma p188 : ((R1.drop 188).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p188_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p189_w : {_u : Unit // ((R1.drop 189).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p188_w.1, by decide +kernel⟩
lemma p189 : ((R1.drop 189).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p189_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p190_w : {_u : Unit // ((R1.drop 190).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p189_w.1, by decide +kernel⟩
lemma p190 : ((R1.drop 190).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p190_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p191_w : {_u : Unit // ((R1.drop 191).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p190_w.1, by decide +kernel⟩
lemma p191 : ((R1.drop 191).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p191_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p192_w : {_u : Unit // ((R1.drop 192).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p191_w.1, by decide +kernel⟩
lemma p192 : ((R1.drop 192).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p192_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p193_w : {_u : Unit // ((R1.drop 193).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p192_w.1, by decide +kernel⟩
lemma p193 : ((R1.drop 193).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p193_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p194_w : {_u : Unit // ((R1.drop 194).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p193_w.1, by decide +kernel⟩
lemma p194 : ((R1.drop 194).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p194_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p195_w : {_u : Unit // ((R1.drop 195).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p194_w.1, by decide +kernel⟩
lemma p195 : ((R1.drop 195).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p195_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p196_w : {_u : Unit // ((R1.drop 196).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p195_w.1, by decide +kernel⟩
lemma p196 : ((R1.drop 196).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p196_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p197_w : {_u : Unit // ((R1.drop 197).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p196_w.1, by decide +kernel⟩
lemma p197 : ((R1.drop 197).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p197_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p198_w : {_u : Unit // ((R1.drop 198).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p197_w.1, by decide +kernel⟩
lemma p198 : ((R1.drop 198).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p198_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p199_w : {_u : Unit // ((R1.drop 199).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p198_w.1, by decide +kernel⟩
lemma p199 : ((R1.drop 199).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p199_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p200_w : {_u : Unit // ((R1.drop 200).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p199_w.1, by decide +kernel⟩
lemma p200 : ((R1.drop 200).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p200_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p201_w : {_u : Unit // ((R1.drop 201).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p200_w.1, by decide +kernel⟩
lemma p201 : ((R1.drop 201).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p201_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p202_w : {_u : Unit // ((R1.drop 202).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p201_w.1, by decide +kernel⟩
lemma p202 : ((R1.drop 202).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p202_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p203_w : {_u : Unit // ((R1.drop 203).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p202_w.1, by decide +kernel⟩
lemma p203 : ((R1.drop 203).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p203_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p204_w : {_u : Unit // ((R1.drop 204).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p203_w.1, by decide +kernel⟩
lemma p204 : ((R1.drop 204).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p204_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p205_w : {_u : Unit // ((R1.drop 205).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p204_w.1, by decide +kernel⟩
lemma p205 : ((R1.drop 205).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p205_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p206_w : {_u : Unit // ((R1.drop 206).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p205_w.1, by decide +kernel⟩
lemma p206 : ((R1.drop 206).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p206_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p207_w : {_u : Unit // ((R1.drop 207).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p206_w.1, by decide +kernel⟩
lemma p207 : ((R1.drop 207).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p207_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p208_w : {_u : Unit // ((R1.drop 208).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p207_w.1, by decide +kernel⟩
lemma p208 : ((R1.drop 208).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p208_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p209_w : {_u : Unit // ((R1.drop 209).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p208_w.1, by decide +kernel⟩
lemma p209 : ((R1.drop 209).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p209_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p210_w : {_u : Unit // ((R1.drop 210).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p209_w.1, by decide +kernel⟩
lemma p210 : ((R1.drop 210).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p210_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p211_w : {_u : Unit // ((R1.drop 211).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p210_w.1, by decide +kernel⟩
lemma p211 : ((R1.drop 211).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p211_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p212_w : {_u : Unit // ((R1.drop 212).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p211_w.1, by decide +kernel⟩
lemma p212 : ((R1.drop 212).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p212_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p213_w : {_u : Unit // ((R1.drop 213).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p212_w.1, by decide +kernel⟩
lemma p213 : ((R1.drop 213).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p213_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p214_w : {_u : Unit // ((R1.drop 214).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p213_w.1, by decide +kernel⟩
lemma p214 : ((R1.drop 214).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p214_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p215_w : {_u : Unit // ((R1.drop 215).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p214_w.1, by decide +kernel⟩
lemma p215 : ((R1.drop 215).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p215_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p216_w : {_u : Unit // ((R1.drop 216).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p215_w.1, by decide +kernel⟩
lemma p216 : ((R1.drop 216).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p216_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p217_w : {_u : Unit // ((R1.drop 217).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p216_w.1, by decide +kernel⟩
lemma p217 : ((R1.drop 217).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p217_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p218_w : {_u : Unit // ((R1.drop 218).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p217_w.1, by decide +kernel⟩
lemma p218 : ((R1.drop 218).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p218_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p219_w : {_u : Unit // ((R1.drop 219).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p218_w.1, by decide +kernel⟩
lemma p219 : ((R1.drop 219).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p219_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p220_w : {_u : Unit // ((R1.drop 220).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p219_w.1, by decide +kernel⟩
lemma p220 : ((R1.drop 220).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p220_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p221_w : {_u : Unit // ((R1.drop 221).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p220_w.1, by decide +kernel⟩
lemma p221 : ((R1.drop 221).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p221_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p222_w : {_u : Unit // ((R1.drop 222).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p221_w.1, by decide +kernel⟩
lemma p222 : ((R1.drop 222).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p222_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p223_w : {_u : Unit // ((R1.drop 223).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p222_w.1, by decide +kernel⟩
lemma p223 : ((R1.drop 223).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p223_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p224_w : {_u : Unit // ((R1.drop 224).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p223_w.1, by decide +kernel⟩
lemma p224 : ((R1.drop 224).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p224_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p225_w : {_u : Unit // ((R1.drop 225).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p224_w.1, by decide +kernel⟩
lemma p225 : ((R1.drop 225).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p225_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p226_w : {_u : Unit // ((R1.drop 226).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p225_w.1, by decide +kernel⟩
lemma p226 : ((R1.drop 226).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p226_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p227_w : {_u : Unit // ((R1.drop 227).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p226_w.1, by decide +kernel⟩
lemma p227 : ((R1.drop 227).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p227_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p228_w : {_u : Unit // ((R1.drop 228).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p227_w.1, by decide +kernel⟩
lemma p228 : ((R1.drop 228).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p228_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p229_w : {_u : Unit // ((R1.drop 229).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p228_w.1, by decide +kernel⟩
lemma p229 : ((R1.drop 229).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p229_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p230_w : {_u : Unit // ((R1.drop 230).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p229_w.1, by decide +kernel⟩
lemma p230 : ((R1.drop 230).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p230_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p231_w : {_u : Unit // ((R1.drop 231).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p230_w.1, by decide +kernel⟩
lemma p231 : ((R1.drop 231).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p231_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p232_w : {_u : Unit // ((R1.drop 232).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p231_w.1, by decide +kernel⟩
lemma p232 : ((R1.drop 232).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p232_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p233_w : {_u : Unit // ((R1.drop 233).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p232_w.1, by decide +kernel⟩
lemma p233 : ((R1.drop 233).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p233_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p234_w : {_u : Unit // ((R1.drop 234).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p233_w.1, by decide +kernel⟩
lemma p234 : ((R1.drop 234).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p234_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p235_w : {_u : Unit // ((R1.drop 235).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p234_w.1, by decide +kernel⟩
lemma p235 : ((R1.drop 235).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p235_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p236_w : {_u : Unit // ((R1.drop 236).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p235_w.1, by decide +kernel⟩
lemma p236 : ((R1.drop 236).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p236_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p237_w : {_u : Unit // ((R1.drop 237).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p236_w.1, by decide +kernel⟩
lemma p237 : ((R1.drop 237).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p237_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p238_w : {_u : Unit // ((R1.drop 238).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p237_w.1, by decide +kernel⟩
lemma p238 : ((R1.drop 238).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p238_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p239_w : {_u : Unit // ((R1.drop 239).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p238_w.1, by decide +kernel⟩
lemma p239 : ((R1.drop 239).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p239_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p240_w : {_u : Unit // ((R1.drop 240).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p239_w.1, by decide +kernel⟩
lemma p240 : ((R1.drop 240).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p240_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p241_w : {_u : Unit // ((R1.drop 241).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p240_w.1, by decide +kernel⟩
lemma p241 : ((R1.drop 241).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p241_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p242_w : {_u : Unit // ((R1.drop 242).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p241_w.1, by decide +kernel⟩
lemma p242 : ((R1.drop 242).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p242_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p243_w : {_u : Unit // ((R1.drop 243).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p242_w.1, by decide +kernel⟩
lemma p243 : ((R1.drop 243).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p243_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p244_w : {_u : Unit // ((R1.drop 244).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p243_w.1, by decide +kernel⟩
lemma p244 : ((R1.drop 244).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p244_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p245_w : {_u : Unit // ((R1.drop 245).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p244_w.1, by decide +kernel⟩
lemma p245 : ((R1.drop 245).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p245_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p246_w : {_u : Unit // ((R1.drop 246).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p245_w.1, by decide +kernel⟩
lemma p246 : ((R1.drop 246).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p246_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p247_w : {_u : Unit // ((R1.drop 247).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p246_w.1, by decide +kernel⟩
lemma p247 : ((R1.drop 247).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p247_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p248_w : {_u : Unit // ((R1.drop 248).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p247_w.1, by decide +kernel⟩
lemma p248 : ((R1.drop 248).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p248_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p249_w : {_u : Unit // ((R1.drop 249).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p248_w.1, by decide +kernel⟩
lemma p249 : ((R1.drop 249).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p249_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p250_w : {_u : Unit // ((R1.drop 250).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p249_w.1, by decide +kernel⟩
lemma p250 : ((R1.drop 250).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p250_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p251_w : {_u : Unit // ((R1.drop 251).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p250_w.1, by decide +kernel⟩
lemma p251 : ((R1.drop 251).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p251_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p252_w : {_u : Unit // ((R1.drop 252).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p251_w.1, by decide +kernel⟩
lemma p252 : ((R1.drop 252).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p252_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p253_w : {_u : Unit // ((R1.drop 253).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p252_w.1, by decide +kernel⟩
lemma p253 : ((R1.drop 253).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p253_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p254_w : {_u : Unit // ((R1.drop 254).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p253_w.1, by decide +kernel⟩
lemma p254 : ((R1.drop 254).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p254_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p255_w : {_u : Unit // ((R1.drop 255).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p254_w.1, by decide +kernel⟩
lemma p255 : ((R1.drop 255).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p255_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p256_w : {_u : Unit // ((R1.drop 256).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p255_w.1, by decide +kernel⟩
lemma p256 : ((R1.drop 256).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p256_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p257_w : {_u : Unit // ((R1.drop 257).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p256_w.1, by decide +kernel⟩
lemma p257 : ((R1.drop 257).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p257_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p258_w : {_u : Unit // ((R1.drop 258).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p257_w.1, by decide +kernel⟩
lemma p258 : ((R1.drop 258).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p258_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p259_w : {_u : Unit // ((R1.drop 259).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p258_w.1, by decide +kernel⟩
lemma p259 : ((R1.drop 259).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p259_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p260_w : {_u : Unit // ((R1.drop 260).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p259_w.1, by decide +kernel⟩
lemma p260 : ((R1.drop 260).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p260_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p261_w : {_u : Unit // ((R1.drop 261).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p260_w.1, by decide +kernel⟩
lemma p261 : ((R1.drop 261).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p261_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p262_w : {_u : Unit // ((R1.drop 262).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p261_w.1, by decide +kernel⟩
lemma p262 : ((R1.drop 262).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p262_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p263_w : {_u : Unit // ((R1.drop 263).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p262_w.1, by decide +kernel⟩
lemma p263 : ((R1.drop 263).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p263_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p264_w : {_u : Unit // ((R1.drop 264).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p263_w.1, by decide +kernel⟩
lemma p264 : ((R1.drop 264).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p264_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p265_w : {_u : Unit // ((R1.drop 265).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p264_w.1, by decide +kernel⟩
lemma p265 : ((R1.drop 265).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p265_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p266_w : {_u : Unit // ((R1.drop 266).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p265_w.1, by decide +kernel⟩
lemma p266 : ((R1.drop 266).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p266_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p267_w : {_u : Unit // ((R1.drop 267).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p266_w.1, by decide +kernel⟩
lemma p267 : ((R1.drop 267).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p267_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p268_w : {_u : Unit // ((R1.drop 268).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p267_w.1, by decide +kernel⟩
lemma p268 : ((R1.drop 268).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p268_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p269_w : {_u : Unit // ((R1.drop 269).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p268_w.1, by decide +kernel⟩
lemma p269 : ((R1.drop 269).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p269_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p270_w : {_u : Unit // ((R1.drop 270).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p269_w.1, by decide +kernel⟩
lemma p270 : ((R1.drop 270).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p270_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p271_w : {_u : Unit // ((R1.drop 271).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p270_w.1, by decide +kernel⟩
lemma p271 : ((R1.drop 271).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p271_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p272_w : {_u : Unit // ((R1.drop 272).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p271_w.1, by decide +kernel⟩
lemma p272 : ((R1.drop 272).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p272_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p273_w : {_u : Unit // ((R1.drop 273).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p272_w.1, by decide +kernel⟩
lemma p273 : ((R1.drop 273).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p273_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p274_w : {_u : Unit // ((R1.drop 274).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p273_w.1, by decide +kernel⟩
lemma p274 : ((R1.drop 274).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p274_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p275_w : {_u : Unit // ((R1.drop 275).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p274_w.1, by decide +kernel⟩
lemma p275 : ((R1.drop 275).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p275_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p276_w : {_u : Unit // ((R1.drop 276).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p275_w.1, by decide +kernel⟩
lemma p276 : ((R1.drop 276).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p276_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p277_w : {_u : Unit // ((R1.drop 277).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p276_w.1, by decide +kernel⟩
lemma p277 : ((R1.drop 277).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p277_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p278_w : {_u : Unit // ((R1.drop 278).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p277_w.1, by decide +kernel⟩
lemma p278 : ((R1.drop 278).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p278_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p279_w : {_u : Unit // ((R1.drop 279).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p278_w.1, by decide +kernel⟩
lemma p279 : ((R1.drop 279).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p279_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p280_w : {_u : Unit // ((R1.drop 280).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p279_w.1, by decide +kernel⟩
lemma p280 : ((R1.drop 280).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p280_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p281_w : {_u : Unit // ((R1.drop 281).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p280_w.1, by decide +kernel⟩
lemma p281 : ((R1.drop 281).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p281_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p282_w : {_u : Unit // ((R1.drop 282).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p281_w.1, by decide +kernel⟩
lemma p282 : ((R1.drop 282).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p282_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p283_w : {_u : Unit // ((R1.drop 283).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p282_w.1, by decide +kernel⟩
lemma p283 : ((R1.drop 283).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p283_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p284_w : {_u : Unit // ((R1.drop 284).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p283_w.1, by decide +kernel⟩
lemma p284 : ((R1.drop 284).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p284_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p285_w : {_u : Unit // ((R1.drop 285).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p284_w.1, by decide +kernel⟩
lemma p285 : ((R1.drop 285).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p285_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p286_w : {_u : Unit // ((R1.drop 286).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p285_w.1, by decide +kernel⟩
lemma p286 : ((R1.drop 286).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p286_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p287_w : {_u : Unit // ((R1.drop 287).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p286_w.1, by decide +kernel⟩
lemma p287 : ((R1.drop 287).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p287_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p288_w : {_u : Unit // ((R1.drop 288).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p287_w.1, by decide +kernel⟩
lemma p288 : ((R1.drop 288).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p288_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p289_w : {_u : Unit // ((R1.drop 289).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p288_w.1, by decide +kernel⟩
lemma p289 : ((R1.drop 289).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p289_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p290_w : {_u : Unit // ((R1.drop 290).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p289_w.1, by decide +kernel⟩
lemma p290 : ((R1.drop 290).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p290_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p291_w : {_u : Unit // ((R1.drop 291).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p290_w.1, by decide +kernel⟩
lemma p291 : ((R1.drop 291).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p291_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p292_w : {_u : Unit // ((R1.drop 292).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p291_w.1, by decide +kernel⟩
lemma p292 : ((R1.drop 292).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p292_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p293_w : {_u : Unit // ((R1.drop 293).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p292_w.1, by decide +kernel⟩
lemma p293 : ((R1.drop 293).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p293_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p294_w : {_u : Unit // ((R1.drop 294).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p293_w.1, by decide +kernel⟩
lemma p294 : ((R1.drop 294).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p294_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p295_w : {_u : Unit // ((R1.drop 295).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p294_w.1, by decide +kernel⟩
lemma p295 : ((R1.drop 295).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p295_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p296_w : {_u : Unit // ((R1.drop 296).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p295_w.1, by decide +kernel⟩
lemma p296 : ((R1.drop 296).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p296_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p297_w : {_u : Unit // ((R1.drop 297).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p296_w.1, by decide +kernel⟩
lemma p297 : ((R1.drop 297).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p297_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p298_w : {_u : Unit // ((R1.drop 298).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p297_w.1, by decide +kernel⟩
lemma p298 : ((R1.drop 298).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p298_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p299_w : {_u : Unit // ((R1.drop 299).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p298_w.1, by decide +kernel⟩
lemma p299 : ((R1.drop 299).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p299_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p300_w : {_u : Unit // ((R1.drop 300).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p299_w.1, by decide +kernel⟩
lemma p300 : ((R1.drop 300).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p300_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p301_w : {_u : Unit // ((R1.drop 301).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p300_w.1, by decide +kernel⟩
lemma p301 : ((R1.drop 301).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p301_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p302_w : {_u : Unit // ((R1.drop 302).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p301_w.1, by decide +kernel⟩
lemma p302 : ((R1.drop 302).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p302_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p303_w : {_u : Unit // ((R1.drop 303).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p302_w.1, by decide +kernel⟩
lemma p303 : ((R1.drop 303).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p303_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p304_w : {_u : Unit // ((R1.drop 304).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p303_w.1, by decide +kernel⟩
lemma p304 : ((R1.drop 304).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p304_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p305_w : {_u : Unit // ((R1.drop 305).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p304_w.1, by decide +kernel⟩
lemma p305 : ((R1.drop 305).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p305_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p306_w : {_u : Unit // ((R1.drop 306).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p305_w.1, by decide +kernel⟩
lemma p306 : ((R1.drop 306).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p306_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p307_w : {_u : Unit // ((R1.drop 307).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p306_w.1, by decide +kernel⟩
lemma p307 : ((R1.drop 307).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p307_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p308_w : {_u : Unit // ((R1.drop 308).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p307_w.1, by decide +kernel⟩
lemma p308 : ((R1.drop 308).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p308_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p309_w : {_u : Unit // ((R1.drop 309).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p308_w.1, by decide +kernel⟩
lemma p309 : ((R1.drop 309).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p309_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p310_w : {_u : Unit // ((R1.drop 310).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p309_w.1, by decide +kernel⟩
lemma p310 : ((R1.drop 310).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p310_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p311_w : {_u : Unit // ((R1.drop 311).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p310_w.1, by decide +kernel⟩
lemma p311 : ((R1.drop 311).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p311_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p312_w : {_u : Unit // ((R1.drop 312).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p311_w.1, by decide +kernel⟩
lemma p312 : ((R1.drop 312).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p312_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p313_w : {_u : Unit // ((R1.drop 313).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p312_w.1, by decide +kernel⟩
lemma p313 : ((R1.drop 313).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p313_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p314_w : {_u : Unit // ((R1.drop 314).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p313_w.1, by decide +kernel⟩
lemma p314 : ((R1.drop 314).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p314_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p315_w : {_u : Unit // ((R1.drop 315).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p314_w.1, by decide +kernel⟩
lemma p315 : ((R1.drop 315).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p315_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p316_w : {_u : Unit // ((R1.drop 316).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p315_w.1, by decide +kernel⟩
lemma p316 : ((R1.drop 316).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p316_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p317_w : {_u : Unit // ((R1.drop 317).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p316_w.1, by decide +kernel⟩
lemma p317 : ((R1.drop 317).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p317_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p318_w : {_u : Unit // ((R1.drop 318).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p317_w.1, by decide +kernel⟩
lemma p318 : ((R1.drop 318).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p318_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p319_w : {_u : Unit // ((R1.drop 319).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p318_w.1, by decide +kernel⟩
lemma p319 : ((R1.drop 319).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p319_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p320_w : {_u : Unit // ((R1.drop 320).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p319_w.1, by decide +kernel⟩
lemma p320 : ((R1.drop 320).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p320_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p321_w : {_u : Unit // ((R1.drop 321).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p320_w.1, by decide +kernel⟩
lemma p321 : ((R1.drop 321).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p321_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p322_w : {_u : Unit // ((R1.drop 322).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p321_w.1, by decide +kernel⟩
lemma p322 : ((R1.drop 322).take 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p322_w.2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p323_w : {_u : Unit // (R1.drop 323).all (fun c => !forceL c (gnext 10 (noptG 10))) = true} := ⟨p322_w.1, by decide +kernel⟩
lemma p323 : (R1.drop 323).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p323_w.2
lemma tail_323 : (R1.drop 323).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := p323
lemma tail_322 : (R1.drop 322).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 322 1 p322 tail_323
lemma tail_321 : (R1.drop 321).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 321 1 p321 tail_322
lemma tail_320 : (R1.drop 320).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 320 1 p320 tail_321
lemma tail_319 : (R1.drop 319).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 319 1 p319 tail_320
lemma tail_318 : (R1.drop 318).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 318 1 p318 tail_319
lemma tail_317 : (R1.drop 317).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 317 1 p317 tail_318
lemma tail_316 : (R1.drop 316).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 316 1 p316 tail_317
lemma tail_315 : (R1.drop 315).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 315 1 p315 tail_316
lemma tail_314 : (R1.drop 314).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 314 1 p314 tail_315
lemma tail_313 : (R1.drop 313).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 313 1 p313 tail_314
lemma tail_312 : (R1.drop 312).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 312 1 p312 tail_313
lemma tail_311 : (R1.drop 311).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 311 1 p311 tail_312
lemma tail_310 : (R1.drop 310).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 310 1 p310 tail_311
lemma tail_309 : (R1.drop 309).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 309 1 p309 tail_310
lemma tail_308 : (R1.drop 308).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 308 1 p308 tail_309
lemma tail_307 : (R1.drop 307).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 307 1 p307 tail_308
lemma tail_306 : (R1.drop 306).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 306 1 p306 tail_307
lemma tail_305 : (R1.drop 305).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 305 1 p305 tail_306
lemma tail_304 : (R1.drop 304).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 304 1 p304 tail_305
lemma tail_303 : (R1.drop 303).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 303 1 p303 tail_304
lemma tail_302 : (R1.drop 302).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 302 1 p302 tail_303
lemma tail_301 : (R1.drop 301).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 301 1 p301 tail_302
lemma tail_300 : (R1.drop 300).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 300 1 p300 tail_301
lemma tail_299 : (R1.drop 299).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 299 1 p299 tail_300
lemma tail_298 : (R1.drop 298).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 298 1 p298 tail_299
lemma tail_297 : (R1.drop 297).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 297 1 p297 tail_298
lemma tail_296 : (R1.drop 296).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 296 1 p296 tail_297
lemma tail_295 : (R1.drop 295).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 295 1 p295 tail_296
lemma tail_294 : (R1.drop 294).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 294 1 p294 tail_295
lemma tail_293 : (R1.drop 293).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 293 1 p293 tail_294
lemma tail_292 : (R1.drop 292).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 292 1 p292 tail_293
lemma tail_291 : (R1.drop 291).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 291 1 p291 tail_292
lemma tail_290 : (R1.drop 290).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 290 1 p290 tail_291
lemma tail_289 : (R1.drop 289).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 289 1 p289 tail_290
lemma tail_288 : (R1.drop 288).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 288 1 p288 tail_289
lemma tail_287 : (R1.drop 287).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 287 1 p287 tail_288
lemma tail_286 : (R1.drop 286).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 286 1 p286 tail_287
lemma tail_285 : (R1.drop 285).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 285 1 p285 tail_286
lemma tail_284 : (R1.drop 284).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 284 1 p284 tail_285
lemma tail_283 : (R1.drop 283).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 283 1 p283 tail_284
lemma tail_282 : (R1.drop 282).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 282 1 p282 tail_283
lemma tail_281 : (R1.drop 281).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 281 1 p281 tail_282
lemma tail_280 : (R1.drop 280).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 280 1 p280 tail_281
lemma tail_279 : (R1.drop 279).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 279 1 p279 tail_280
lemma tail_278 : (R1.drop 278).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 278 1 p278 tail_279
lemma tail_277 : (R1.drop 277).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 277 1 p277 tail_278
lemma tail_276 : (R1.drop 276).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 276 1 p276 tail_277
lemma tail_275 : (R1.drop 275).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 275 1 p275 tail_276
lemma tail_274 : (R1.drop 274).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 274 1 p274 tail_275
lemma tail_273 : (R1.drop 273).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 273 1 p273 tail_274
lemma tail_272 : (R1.drop 272).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 272 1 p272 tail_273
lemma tail_271 : (R1.drop 271).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 271 1 p271 tail_272
lemma tail_270 : (R1.drop 270).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 270 1 p270 tail_271
lemma tail_269 : (R1.drop 269).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 269 1 p269 tail_270
lemma tail_268 : (R1.drop 268).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 268 1 p268 tail_269
lemma tail_267 : (R1.drop 267).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 267 1 p267 tail_268
lemma tail_266 : (R1.drop 266).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 266 1 p266 tail_267
lemma tail_265 : (R1.drop 265).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 265 1 p265 tail_266
lemma tail_264 : (R1.drop 264).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 264 1 p264 tail_265
lemma tail_263 : (R1.drop 263).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 263 1 p263 tail_264
lemma tail_262 : (R1.drop 262).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 262 1 p262 tail_263
lemma tail_261 : (R1.drop 261).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 261 1 p261 tail_262
lemma tail_260 : (R1.drop 260).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 260 1 p260 tail_261
lemma tail_259 : (R1.drop 259).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 259 1 p259 tail_260
lemma tail_258 : (R1.drop 258).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 258 1 p258 tail_259
lemma tail_257 : (R1.drop 257).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 257 1 p257 tail_258
lemma tail_256 : (R1.drop 256).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 256 1 p256 tail_257
lemma tail_255 : (R1.drop 255).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 255 1 p255 tail_256
lemma tail_254 : (R1.drop 254).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 254 1 p254 tail_255
lemma tail_253 : (R1.drop 253).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 253 1 p253 tail_254
lemma tail_252 : (R1.drop 252).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 252 1 p252 tail_253
lemma tail_251 : (R1.drop 251).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 251 1 p251 tail_252
lemma tail_250 : (R1.drop 250).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 250 1 p250 tail_251
lemma tail_249 : (R1.drop 249).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 249 1 p249 tail_250
lemma tail_248 : (R1.drop 248).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 248 1 p248 tail_249
lemma tail_247 : (R1.drop 247).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 247 1 p247 tail_248
lemma tail_246 : (R1.drop 246).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 246 1 p246 tail_247
lemma tail_245 : (R1.drop 245).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 245 1 p245 tail_246
lemma tail_244 : (R1.drop 244).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 244 1 p244 tail_245
lemma tail_243 : (R1.drop 243).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 243 1 p243 tail_244
lemma tail_242 : (R1.drop 242).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 242 1 p242 tail_243
lemma tail_241 : (R1.drop 241).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 241 1 p241 tail_242
lemma tail_240 : (R1.drop 240).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 240 1 p240 tail_241
lemma tail_239 : (R1.drop 239).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 239 1 p239 tail_240
lemma tail_238 : (R1.drop 238).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 238 1 p238 tail_239
lemma tail_237 : (R1.drop 237).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 237 1 p237 tail_238
lemma tail_236 : (R1.drop 236).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 236 1 p236 tail_237
lemma tail_235 : (R1.drop 235).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 235 1 p235 tail_236
lemma tail_234 : (R1.drop 234).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 234 1 p234 tail_235
lemma tail_233 : (R1.drop 233).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 233 1 p233 tail_234
lemma tail_232 : (R1.drop 232).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 232 1 p232 tail_233
lemma tail_231 : (R1.drop 231).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 231 1 p231 tail_232
lemma tail_230 : (R1.drop 230).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 230 1 p230 tail_231
lemma tail_229 : (R1.drop 229).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 229 1 p229 tail_230
lemma tail_228 : (R1.drop 228).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 228 1 p228 tail_229
lemma tail_227 : (R1.drop 227).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 227 1 p227 tail_228
lemma tail_226 : (R1.drop 226).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 226 1 p226 tail_227
lemma tail_225 : (R1.drop 225).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 225 1 p225 tail_226
lemma tail_224 : (R1.drop 224).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 224 1 p224 tail_225
lemma tail_223 : (R1.drop 223).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 223 1 p223 tail_224
lemma tail_222 : (R1.drop 222).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 222 1 p222 tail_223
lemma tail_221 : (R1.drop 221).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 221 1 p221 tail_222
lemma tail_220 : (R1.drop 220).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 220 1 p220 tail_221
lemma tail_219 : (R1.drop 219).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 219 1 p219 tail_220
lemma tail_218 : (R1.drop 218).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 218 1 p218 tail_219
lemma tail_217 : (R1.drop 217).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 217 1 p217 tail_218
lemma tail_216 : (R1.drop 216).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 216 1 p216 tail_217
lemma tail_215 : (R1.drop 215).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 215 1 p215 tail_216
lemma tail_214 : (R1.drop 214).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 214 1 p214 tail_215
lemma tail_213 : (R1.drop 213).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 213 1 p213 tail_214
lemma tail_212 : (R1.drop 212).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 212 1 p212 tail_213
lemma tail_211 : (R1.drop 211).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 211 1 p211 tail_212
lemma tail_210 : (R1.drop 210).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 210 1 p210 tail_211
lemma tail_209 : (R1.drop 209).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 209 1 p209 tail_210
lemma tail_208 : (R1.drop 208).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 208 1 p208 tail_209
lemma tail_207 : (R1.drop 207).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 207 1 p207 tail_208
lemma tail_206 : (R1.drop 206).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 206 1 p206 tail_207
lemma tail_205 : (R1.drop 205).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 205 1 p205 tail_206
lemma tail_204 : (R1.drop 204).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 204 1 p204 tail_205
lemma tail_203 : (R1.drop 203).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 203 1 p203 tail_204
lemma tail_202 : (R1.drop 202).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 202 1 p202 tail_203
lemma tail_201 : (R1.drop 201).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 201 1 p201 tail_202
lemma tail_200 : (R1.drop 200).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 200 1 p200 tail_201
lemma tail_199 : (R1.drop 199).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 199 1 p199 tail_200
lemma tail_198 : (R1.drop 198).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 198 1 p198 tail_199
lemma tail_197 : (R1.drop 197).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 197 1 p197 tail_198
lemma tail_196 : (R1.drop 196).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 196 1 p196 tail_197
lemma tail_195 : (R1.drop 195).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 195 1 p195 tail_196
lemma tail_194 : (R1.drop 194).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 194 1 p194 tail_195
lemma tail_193 : (R1.drop 193).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 193 1 p193 tail_194
lemma tail_192 : (R1.drop 192).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 192 1 p192 tail_193
lemma tail_191 : (R1.drop 191).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 191 1 p191 tail_192
lemma tail_190 : (R1.drop 190).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 190 1 p190 tail_191
lemma tail_189 : (R1.drop 189).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 189 1 p189 tail_190
lemma tail_188 : (R1.drop 188).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 188 1 p188 tail_189
lemma tail_187 : (R1.drop 187).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 187 1 p187 tail_188
lemma tail_186 : (R1.drop 186).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 186 1 p186 tail_187
lemma tail_185 : (R1.drop 185).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 185 1 p185 tail_186
lemma tail_184 : (R1.drop 184).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 184 1 p184 tail_185
lemma tail_183 : (R1.drop 183).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 183 1 p183 tail_184
lemma tail_182 : (R1.drop 182).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 182 1 p182 tail_183
lemma tail_181 : (R1.drop 181).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 181 1 p181 tail_182
lemma tail_180 : (R1.drop 180).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 180 1 p180 tail_181
lemma tail_179 : (R1.drop 179).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 179 1 p179 tail_180
lemma tail_178 : (R1.drop 178).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 178 1 p178 tail_179
lemma tail_177 : (R1.drop 177).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 177 1 p177 tail_178
lemma tail_176 : (R1.drop 176).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 176 1 p176 tail_177
lemma tail_175 : (R1.drop 175).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 175 1 p175 tail_176
lemma tail_174 : (R1.drop 174).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 174 1 p174 tail_175
lemma tail_173 : (R1.drop 173).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 173 1 p173 tail_174
lemma tail_172 : (R1.drop 172).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 172 1 p172 tail_173
lemma tail_171 : (R1.drop 171).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 171 1 p171 tail_172
lemma tail_170 : (R1.drop 170).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 170 1 p170 tail_171
lemma tail_169 : (R1.drop 169).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 169 1 p169 tail_170
lemma tail_168 : (R1.drop 168).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 168 1 p168 tail_169
lemma tail_167 : (R1.drop 167).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 167 1 p167 tail_168
lemma tail_166 : (R1.drop 166).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 166 1 p166 tail_167
lemma tail_165 : (R1.drop 165).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 165 1 p165 tail_166
lemma tail_164 : (R1.drop 164).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 164 1 p164 tail_165
lemma tail_163 : (R1.drop 163).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 163 1 p163 tail_164
lemma tail_162 : (R1.drop 162).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 162 1 p162 tail_163
lemma tail_161 : (R1.drop 161).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 161 1 p161 tail_162
lemma tail_160 : (R1.drop 160).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 160 1 p160 tail_161
lemma tail_159 : (R1.drop 159).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 159 1 p159 tail_160
lemma tail_158 : (R1.drop 158).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 158 1 p158 tail_159
lemma tail_157 : (R1.drop 157).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 157 1 p157 tail_158
lemma tail_156 : (R1.drop 156).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 156 1 p156 tail_157
lemma tail_155 : (R1.drop 155).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 155 1 p155 tail_156
lemma tail_154 : (R1.drop 154).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 154 1 p154 tail_155
lemma tail_153 : (R1.drop 153).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 153 1 p153 tail_154
lemma tail_152 : (R1.drop 152).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 152 1 p152 tail_153
lemma tail_151 : (R1.drop 151).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 151 1 p151 tail_152
lemma tail_150 : (R1.drop 150).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 150 1 p150 tail_151
lemma tail_149 : (R1.drop 149).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 149 1 p149 tail_150
lemma tail_148 : (R1.drop 148).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 148 1 p148 tail_149
lemma tail_147 : (R1.drop 147).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 147 1 p147 tail_148
lemma tail_146 : (R1.drop 146).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 146 1 p146 tail_147
lemma tail_145 : (R1.drop 145).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 145 1 p145 tail_146
lemma tail_144 : (R1.drop 144).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 144 1 p144 tail_145
lemma tail_143 : (R1.drop 143).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 143 1 p143 tail_144
lemma tail_142 : (R1.drop 142).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 142 1 p142 tail_143
lemma tail_141 : (R1.drop 141).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 141 1 p141 tail_142
lemma tail_140 : (R1.drop 140).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 140 1 p140 tail_141
lemma tail_139 : (R1.drop 139).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 139 1 p139 tail_140
lemma tail_138 : (R1.drop 138).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 138 1 p138 tail_139
lemma tail_137 : (R1.drop 137).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 137 1 p137 tail_138
lemma tail_136 : (R1.drop 136).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 136 1 p136 tail_137
lemma tail_135 : (R1.drop 135).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 135 1 p135 tail_136
lemma tail_134 : (R1.drop 134).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 134 1 p134 tail_135
lemma tail_133 : (R1.drop 133).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 133 1 p133 tail_134
lemma tail_132 : (R1.drop 132).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 132 1 p132 tail_133
lemma tail_131 : (R1.drop 131).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 131 1 p131 tail_132
lemma tail_130 : (R1.drop 130).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 130 1 p130 tail_131
lemma tail_129 : (R1.drop 129).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 129 1 p129 tail_130
lemma tail_128 : (R1.drop 128).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 128 1 p128 tail_129
lemma tail_127 : (R1.drop 127).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 127 1 p127 tail_128
lemma tail_126 : (R1.drop 126).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 126 1 p126 tail_127
lemma tail_125 : (R1.drop 125).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 125 1 p125 tail_126
lemma tail_124 : (R1.drop 124).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 124 1 p124 tail_125
lemma tail_123 : (R1.drop 123).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 123 1 p123 tail_124
lemma tail_122 : (R1.drop 122).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 122 1 p122 tail_123
lemma tail_121 : (R1.drop 121).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 121 1 p121 tail_122
lemma tail_120 : (R1.drop 120).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 120 1 p120 tail_121
lemma tail_119 : (R1.drop 119).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 119 1 p119 tail_120
lemma tail_118 : (R1.drop 118).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 118 1 p118 tail_119
lemma tail_117 : (R1.drop 117).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 117 1 p117 tail_118
lemma tail_116 : (R1.drop 116).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 116 1 p116 tail_117
lemma tail_115 : (R1.drop 115).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 115 1 p115 tail_116
lemma tail_114 : (R1.drop 114).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 114 1 p114 tail_115
lemma tail_113 : (R1.drop 113).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 113 1 p113 tail_114
lemma tail_112 : (R1.drop 112).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 112 1 p112 tail_113
lemma tail_111 : (R1.drop 111).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 111 1 p111 tail_112
lemma tail_110 : (R1.drop 110).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 110 1 p110 tail_111
lemma tail_109 : (R1.drop 109).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 109 1 p109 tail_110
lemma tail_108 : (R1.drop 108).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 108 1 p108 tail_109
lemma tail_107 : (R1.drop 107).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 107 1 p107 tail_108
lemma tail_106 : (R1.drop 106).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 106 1 p106 tail_107
lemma tail_105 : (R1.drop 105).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 105 1 p105 tail_106
lemma tail_104 : (R1.drop 104).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 104 1 p104 tail_105
lemma tail_103 : (R1.drop 103).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 103 1 p103 tail_104
lemma tail_102 : (R1.drop 102).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 102 1 p102 tail_103
lemma tail_101 : (R1.drop 101).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 101 1 p101 tail_102
lemma tail_100 : (R1.drop 100).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 100 1 p100 tail_101
lemma tail_99 : (R1.drop 99).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 99 1 p99 tail_100
lemma tail_98 : (R1.drop 98).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 98 1 p98 tail_99
lemma tail_97 : (R1.drop 97).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 97 1 p97 tail_98
lemma tail_96 : (R1.drop 96).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 96 1 p96 tail_97
lemma tail_95 : (R1.drop 95).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 95 1 p95 tail_96
lemma tail_94 : (R1.drop 94).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 94 1 p94 tail_95
lemma tail_93 : (R1.drop 93).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 93 1 p93 tail_94
lemma tail_92 : (R1.drop 92).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 92 1 p92 tail_93
lemma tail_91 : (R1.drop 91).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 91 1 p91 tail_92
lemma tail_90 : (R1.drop 90).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 90 1 p90 tail_91
lemma tail_89 : (R1.drop 89).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 89 1 p89 tail_90
lemma tail_88 : (R1.drop 88).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 88 1 p88 tail_89
lemma tail_87 : (R1.drop 87).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 87 1 p87 tail_88
lemma tail_86 : (R1.drop 86).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 86 1 p86 tail_87
lemma tail_85 : (R1.drop 85).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 85 1 p85 tail_86
lemma tail_84 : (R1.drop 84).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 84 1 p84 tail_85
lemma tail_83 : (R1.drop 83).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 83 1 p83 tail_84
lemma tail_82 : (R1.drop 82).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 82 1 p82 tail_83
lemma tail_81 : (R1.drop 81).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 81 1 p81 tail_82
lemma tail_80 : (R1.drop 80).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 80 1 p80 tail_81
lemma tail_79 : (R1.drop 79).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 79 1 p79 tail_80
lemma tail_78 : (R1.drop 78).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 78 1 p78 tail_79
lemma tail_77 : (R1.drop 77).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 77 1 p77 tail_78
lemma tail_76 : (R1.drop 76).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 76 1 p76 tail_77
lemma tail_75 : (R1.drop 75).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 75 1 p75 tail_76
lemma tail_74 : (R1.drop 74).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 74 1 p74 tail_75
lemma tail_73 : (R1.drop 73).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 73 1 p73 tail_74
lemma tail_72 : (R1.drop 72).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 72 1 p72 tail_73
lemma tail_71 : (R1.drop 71).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 71 1 p71 tail_72
lemma tail_70 : (R1.drop 70).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 70 1 p70 tail_71
lemma tail_69 : (R1.drop 69).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 69 1 p69 tail_70
lemma tail_68 : (R1.drop 68).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 68 1 p68 tail_69
lemma tail_67 : (R1.drop 67).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 67 1 p67 tail_68
lemma tail_66 : (R1.drop 66).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 66 1 p66 tail_67
lemma tail_65 : (R1.drop 65).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 65 1 p65 tail_66
lemma tail_64 : (R1.drop 64).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 64 1 p64 tail_65
lemma tail_63 : (R1.drop 63).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 63 1 p63 tail_64
lemma tail_62 : (R1.drop 62).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 62 1 p62 tail_63
lemma tail_61 : (R1.drop 61).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 61 1 p61 tail_62
lemma tail_60 : (R1.drop 60).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 60 1 p60 tail_61
lemma tail_59 : (R1.drop 59).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 59 1 p59 tail_60
lemma tail_58 : (R1.drop 58).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 58 1 p58 tail_59
lemma tail_57 : (R1.drop 57).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 57 1 p57 tail_58
lemma tail_56 : (R1.drop 56).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 56 1 p56 tail_57
lemma tail_55 : (R1.drop 55).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 55 1 p55 tail_56
lemma tail_54 : (R1.drop 54).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 54 1 p54 tail_55
lemma tail_53 : (R1.drop 53).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 53 1 p53 tail_54
lemma tail_52 : (R1.drop 52).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 52 1 p52 tail_53
lemma tail_51 : (R1.drop 51).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 51 1 p51 tail_52
lemma tail_50 : (R1.drop 50).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 50 1 p50 tail_51
lemma tail_49 : (R1.drop 49).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 49 1 p49 tail_50
lemma tail_48 : (R1.drop 48).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 48 1 p48 tail_49
lemma tail_47 : (R1.drop 47).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 47 1 p47 tail_48
lemma tail_46 : (R1.drop 46).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 46 1 p46 tail_47
lemma tail_45 : (R1.drop 45).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 45 1 p45 tail_46
lemma tail_44 : (R1.drop 44).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 44 1 p44 tail_45
lemma tail_43 : (R1.drop 43).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 43 1 p43 tail_44
lemma tail_42 : (R1.drop 42).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 42 1 p42 tail_43
lemma tail_41 : (R1.drop 41).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 41 1 p41 tail_42
lemma tail_40 : (R1.drop 40).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 40 1 p40 tail_41
lemma tail_39 : (R1.drop 39).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 39 1 p39 tail_40
lemma tail_38 : (R1.drop 38).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 38 1 p38 tail_39
lemma tail_37 : (R1.drop 37).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 37 1 p37 tail_38
lemma tail_36 : (R1.drop 36).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 36 1 p36 tail_37
lemma tail_35 : (R1.drop 35).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 35 1 p35 tail_36
lemma tail_34 : (R1.drop 34).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 34 1 p34 tail_35
lemma tail_33 : (R1.drop 33).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 33 1 p33 tail_34
lemma tail_32 : (R1.drop 32).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 32 1 p32 tail_33
lemma tail_31 : (R1.drop 31).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 31 1 p31 tail_32
lemma tail_30 : (R1.drop 30).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 30 1 p30 tail_31
lemma tail_29 : (R1.drop 29).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 29 1 p29 tail_30
lemma tail_28 : (R1.drop 28).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 28 1 p28 tail_29
lemma tail_27 : (R1.drop 27).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 27 1 p27 tail_28
lemma tail_26 : (R1.drop 26).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 26 1 p26 tail_27
lemma tail_25 : (R1.drop 25).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 25 1 p25 tail_26
lemma tail_24 : (R1.drop 24).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 24 1 p24 tail_25
lemma tail_23 : (R1.drop 23).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 23 1 p23 tail_24
lemma tail_22 : (R1.drop 22).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 22 1 p22 tail_23
lemma tail_21 : (R1.drop 21).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 21 1 p21 tail_22
lemma tail_20 : (R1.drop 20).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 20 1 p20 tail_21
lemma tail_19 : (R1.drop 19).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 19 1 p19 tail_20
lemma tail_18 : (R1.drop 18).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 18 1 p18 tail_19
lemma tail_17 : (R1.drop 17).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 17 1 p17 tail_18
lemma tail_16 : (R1.drop 16).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 16 1 p16 tail_17
lemma tail_15 : (R1.drop 15).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 15 1 p15 tail_16
lemma tail_14 : (R1.drop 14).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 14 1 p14 tail_15
lemma tail_13 : (R1.drop 13).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 13 1 p13 tail_14
lemma tail_12 : (R1.drop 12).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 12 1 p12 tail_13
lemma tail_11 : (R1.drop 11).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 11 1 p11 tail_12
lemma tail_10 : (R1.drop 10).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 10 1 p10 tail_11
lemma tail_9 : (R1.drop 9).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 9 1 p9 tail_10
lemma tail_8 : (R1.drop 8).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 8 1 p8 tail_9
lemma tail_7 : (R1.drop 7).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 7 1 p7 tail_8
lemma tail_6 : (R1.drop 6).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 6 1 p6 tail_7
lemma tail_5 : (R1.drop 5).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 5 1 p5 tail_6
lemma tail_4 : (R1.drop 4).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 4 1 p4 tail_5
lemma tail_3 : (R1.drop 3).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 3 1 p3 tail_4
lemma tail_2 : (R1.drop 2).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 2 1 p2 tail_3
lemma tail_1 : (R1.drop 1).all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_next R1 (fun c => !forceL c (gnext 10 (noptG 10))) 1 1 p1 tail_2
lemma leaf_f : R1.all (fun c => !forceL c (gnext 10 (noptG 10))) = true := all_first R1 (fun c => !forceL c (gnext 10 (noptG 10))) 1 (by simpa using p0) tail_1
lemma leaf_ok : R1.all (fun c => !gnext 10 (noptG 10) c) = true := unforce_all 10 R1 leaf_f
lemma roots_ok : ROOTS.all (fun l => !noptG 11 l) = true := expand_refuteG 9 ROOTS ng0 leaf_ok
lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP M60 11 l.toFinset := by
  intro l hl hnd hlive
  have hsub : ∀ w ∈ l, Cons w := fun w hw => cons_of_consB (List.all_eq_true.mp hINPc w
    ((List.mem_sublists.mp (List.mem_filter.mp hl).1).subset hw))
  have h1 := noptG_complete 11 l hnd hlive hsub
  have h2 := List.all_eq_true.mp roots_ok l hl; rw [h1] at h2; exact Bool.noConfusion h2

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 11)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 6 => (2696075776 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvail INP2P.toFinset (beh X2P i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP2P_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond hX2P_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X2P) C.output = M60 := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X2P; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildP C.gates hF 12 X2P INP2P.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := INP2P.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ INP2P.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 11 l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ 11 + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : okRoot l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · cases hnt : NT
      · simp only [Bool.false_and]; exact ncuts0_of_live hl_nd hlive' (Or.inl hnt)
      · cases hlen : Nat.beq l.length (11 + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ ROOTS := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact roots_no_live l hl_root hl_nd hlive'

end CircP
def WitC : Circuit := ⟨[⟨.or,[1,6]⟩,⟨.or,[2,3]⟩,⟨.or,[13,7]⟩,⟨.and,[4,11]⟩,⟨.or,[15,12]⟩,⟨.or,[8,5]⟩,⟨.or,[9,11]⟩,⟨.or,[2,18]⟩,⟨.and,[16,19]⟩,⟨.or,[18,17]⟩,⟨.and,[14,21]⟩,⟨.or,[20,22]⟩], 23⟩

def witOK : GateOp → Bool
  | .and => true
  | .or => true
  | _ => false

theorem witGood : WitC.gates.all (fun g => witOK g.op && decide (g.inputs.length ≤ 2)) = true := by decide

end PEqualNP.Outside.V_meta_124146__k12

theorem PEqualNP.Outside.V_meta_124146__k12 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2696075776 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2696075776 (6 * i.val + j.val)) C →
  12 ≤ C.size)) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_124146__k12.WitC, ?_, by decide, by decide, by decide⟩, ?_⟩
  · intro g hg
    have h := List.all_eq_true.mp PEqualNP.Outside.V_meta_124146__k12.witGood g hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, h2⟩
    revert h1; cases g.op <;> simp [PEqualNP.Outside.V_meta_124146__k12.witOK]
  · intro C hC _ hrep
    by_contra hlt
    exact PEqualNP.Outside.V_meta_124146__k12.refute_core C (fun g hg => by obtain ⟨hop, hl⟩ := hC g hg; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop; exact ⟨by rcases hop with h | h <;> simp [h], hl, fun _ => by rcases hop with h | h <;> simp [h]⟩) (by omega) hrep
