import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Basic

theorem PEqualNP.Outside.L_lib_3052 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (G : SimpleGraph (Fin n)) (I : Finset (Fin n)),
  let V : Finset (Fin n) := Finset.univ
  let C := V \ I
  let ok := fun (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) (q : Nat) =>
    ∃ f : ↥S → Fin q, ∀ u v : ↥S, H.Adj u.val v.val → f u ≠ f v
  (∀ u ∈ I, ∀ v ∈ I, u ≠ v → G.Adj u v) →
  (¬ ∃ f : ↥I → ↥C, Function.Injective f ∧ ∀ i, ¬ G.Adj i.val (f i).val) →
  ∃ A B : Finset (Fin n), A ⊆ I ∧ B ⊆ C ∧ B.card < A.card ∧
    B = C.filter (fun v => ∃ u ∈ A, ¬ G.Adj u v) ∧
    (∃ f : ↥B → ↥A, Function.Injective f ∧ ∀ v, ¬ G.Adj (f v).val v.val) ∧
    ∀ (H : SimpleGraph (Fin n)),
      (∀ u ∈ I, ∀ v, H.Adj u v ↔ G.Adj u v) →
      ∀ q : Nat, ok H V q ↔ A.card ≤ q ∧ ok H (V \ (A ∪ B)) (q - A.card) := by
  intro n G I V C ok hI hM
  classical
  have hC : ∀ v, v ∈ C ↔ v ∉ I := by intro v; simp [C, V]
  let N : Finset (Fin n) → Finset (Fin n) := fun A => C.filter (fun v => ∃ u ∈ A, ¬ G.Adj u v)
  -- a set of clique vertices with fewer non-neighbours outside than its size (Hall)
  have hex : ∃ A, A ⊆ I ∧ (N A).card < A.card := by
    by_contra hno
    simp only [not_exists, not_and, not_lt] at hno
    apply hM
    let t : ↥I → Finset ↥C := fun i => Finset.univ.filter (fun c => ¬ G.Adj i.1 c.1)
    obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 (by
      intro s
      have h1 := hno (s.map (Function.Embedding.subtype _)) (by
        intro x hx
        simp only [Finset.mem_map, Function.Embedding.coe_subtype] at hx
        obtain ⟨i, _, rfl⟩ := hx
        exact i.2)
      have hsub : N (s.map (Function.Embedding.subtype _)) ⊆ (s.biUnion t).map (Function.Embedding.subtype _) := by
        intro v hv
        simp only [N, Finset.mem_filter, Finset.mem_map, Function.Embedding.coe_subtype] at hv
        obtain ⟨hvC, u, ⟨i, hi, rfl⟩, hnadj⟩ := hv
        simp only [Finset.mem_map, Finset.mem_biUnion, Function.Embedding.coe_subtype]
        exact ⟨⟨v, hvC⟩, ⟨i, hi, by simp [t, hnadj]⟩, rfl⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_map] at h1 h2
      omega)
    exact ⟨f, hf, fun i => by simpa [t] using hft i⟩
  -- a smallest such set
  have hk : ∃ k, ∃ A, A ⊆ I ∧ (N A).card < A.card ∧ A.card = k := by
    obtain ⟨A, h1, h2⟩ := hex; exact ⟨_, A, h1, h2, rfl⟩
  obtain ⟨A, hAI, hAd, hAk⟩ := Nat.find_spec hk
  have hmin : ∀ A', A' ⊆ I → (N A').card < A'.card → A.card ≤ A'.card := by
    intro A' h1 h2; rw [hAk]; exact Nat.find_min' hk ⟨A', h1, h2, rfl⟩
  have hBC : N A ⊆ C := by intro v hv; exact (Finset.mem_filter.1 hv).1
  -- the non-neighbours B of A match into A (Hall again, by minimality)
  have hmatch : ∃ m : ↥(N A) → ↥A, Function.Injective m ∧ ∀ v, ¬ G.Adj (m v).val v.val := by
    let t' : ↥(N A) → Finset ↥A := fun v => Finset.univ.filter (fun a => ¬ G.Adj a.1 v.1)
    obtain ⟨m, hm, hmt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t').1 (by
      intro T
      by_contra hlt
      simp only [not_le] at hlt
      let NT : Finset (Fin n) := (T.biUnion t').map (Function.Embedding.subtype _)
      let TT : Finset (Fin n) := T.map (Function.Embedding.subtype _)
      have hNTA : NT ⊆ A := by
        intro x hx
        simp only [NT, Finset.mem_map, Function.Embedding.coe_subtype] at hx
        obtain ⟨a, _, rfl⟩ := hx; exact a.2
      have hTTB : TT ⊆ N A := by
        intro x hx
        simp only [TT, Finset.mem_map, Function.Embedding.coe_subtype] at hx
        obtain ⟨a, _, rfl⟩ := hx; exact a.2
      have hA'I : A \ NT ⊆ I := Finset.sdiff_subset.trans hAI
      have hsubN : N (A \ NT) ⊆ N A \ TT := by
        intro v hv
        simp only [N, Finset.mem_filter, Finset.mem_sdiff] at hv
        obtain ⟨hvC, u, ⟨huA, huNT⟩, hnadj⟩ := hv
        rw [Finset.mem_sdiff]
        refine ⟨?_, ?_⟩
        · simp only [N, Finset.mem_filter]; exact ⟨hvC, u, huA, hnadj⟩
        · intro hvT
          apply huNT
          simp only [TT, Finset.mem_map, Function.Embedding.coe_subtype] at hvT
          obtain ⟨w, hwT, rfl⟩ := hvT
          simp only [NT, Finset.mem_map, Finset.mem_biUnion, Function.Embedding.coe_subtype]
          exact ⟨⟨u, huA⟩, ⟨w, hwT, by simp [t', hnadj]⟩, rfl⟩
      have c1 := Finset.card_le_card hsubN
      rw [Finset.card_sdiff_of_subset hTTB] at c1
      have c2 : (A \ NT).card = A.card - NT.card := Finset.card_sdiff_of_subset hNTA
      have cNT : NT.card = (T.biUnion t').card := Finset.card_map _
      have cTT : TT.card = T.card := Finset.card_map _
      have hTTle : TT.card ≤ (N A).card := Finset.card_le_card hTTB
      have hNTle : NT.card ≤ A.card := Finset.card_le_card hNTA
      have hTne : T.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at hlt
      obtain ⟨w, hw⟩ := hTne
      have hwB := w.2
      simp only [N, Finset.mem_filter] at hwB
      obtain ⟨_, u, huA, hnadj⟩ := hwB
      have huNT : u ∈ NT := by
        simp only [NT, Finset.mem_map, Finset.mem_biUnion, Function.Embedding.coe_subtype]
        exact ⟨⟨u, huA⟩, ⟨w, hw, by simp [t', hnadj]⟩, rfl⟩
      have hNTpos : 0 < NT.card := Finset.card_pos.2 ⟨u, huNT⟩
      have := hmin (A \ NT) hA'I (by omega)
      omega)
    exact ⟨m, hm, fun v => by simpa [t'] using hmt v⟩
  obtain ⟨m, hm, hmt⟩ := hmatch
  refine ⟨A, N A, hAI, hBC, hAd, by ext v; simp [N], ⟨m, hm, hmt⟩, ?_⟩
  intro H hH q
  have hdisj : ∀ z, z ∈ A → z ∉ N A := fun z hz hzB => (hC z).1 (hBC hzB) (hAI hz)
  -- every vertex outside A ∪ B sees all of A
  have hAcl : ∀ u ∈ A, ∀ w, w ∉ A → w ∉ N A → H.Adj u w := by
    intro u hu w hwA hwB
    rw [hH u (hAI hu)]
    by_cases hwI : w ∈ I
    · exact hI u (hAI hu) w hwI (fun h => hwA (h ▸ hu))
    · by_contra hna
      apply hwB
      simp only [N, Finset.mem_filter]; exact ⟨(hC w).2 hwI, u, hu, hna⟩
  constructor
  · rintro ⟨f, hf⟩
    let fv : Fin n → Fin q := fun x => f ⟨x, Finset.mem_univ x⟩
    have hinj : Set.InjOn fv A := by
      intro u hu u' hu' he
      by_contra hne
      exact hf ⟨u, Finset.mem_univ u⟩ ⟨u', Finset.mem_univ u'⟩
        (by rw [hH u (hAI hu)]; exact hI u (hAI hu) u' (hAI hu') hne) he
    have hAq : A.card ≤ q := by
      have := Finset.card_le_card_of_injOn fv (fun x _ => Finset.mem_univ (fv x)) hinj
      simpa using this
    refine ⟨hAq, ?_⟩
    let Free : Finset (Fin q) := Finset.univ \ A.image fv
    have hFc : Free.card = q - A.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injOn hinj,
        Finset.card_univ, Fintype.card_fin]
    have hmemF : ∀ w : Fin n, w ∉ A → w ∉ N A → fv w ∈ Free := by
      intro w hwA hwB
      simp only [Free, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, not_exists, not_and]
      intro u hu he
      exact hf ⟨u, Finset.mem_univ u⟩ ⟨w, Finset.mem_univ _⟩ (hAcl u hu w hwA hwB) he
    let e : ↥Free ≃ Fin (q - A.card) := Free.equivFin.trans (finCongr hFc)
    refine ⟨fun w => e ⟨fv w.1, hmemF w.1
      (by have hw := w.2; simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hw; exact hw.2.1)
      (by have hw := w.2; simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hw; exact hw.2.2)⟩, ?_⟩
    intro w w' hadj he
    have h1 := e.injective he
    simp only [Subtype.mk.injEq] at h1
    exact hf ⟨w.1, Finset.mem_univ _⟩ ⟨w'.1, Finset.mem_univ _⟩ hadj h1
  · rintro ⟨hAq, g, hg⟩
    let eA : ↥A ≃ Fin A.card := A.equivFin
    let fresh : ↥A → Fin q := fun a => ⟨q - A.card + eA a, by have := (eA a).2; omega⟩
    have freshinj : Function.Injective fresh := by
      intro a b h
      simp only [fresh, Fin.mk.injEq] at h
      exact eA.injective (Fin.ext (by omega))
    have freshge : ∀ a, q - A.card ≤ (fresh a).val := fun a => Nat.le_add_right _ _
    let col : Fin n → Fin q := fun x =>
      if hx : x ∈ A then fresh ⟨x, hx⟩
      else if hxB : x ∈ N A then fresh (m ⟨x, hxB⟩)
      else ⟨g ⟨x, by simp [V, hx, hxB]⟩, by have := (g ⟨x, by simp [V, hx, hxB]⟩).2; omega⟩
    have colA : ∀ x (hx : x ∈ A), col x = fresh ⟨x, hx⟩ := by intro x hx; simp [col, hx]
    have colB : ∀ x (hx : x ∉ A) (hxB : x ∈ N A), col x = fresh (m ⟨x, hxB⟩) := by
      intro x hx hxB; simp [col, hx, hxB]
    have colR : ∀ x (hx : x ∉ A) (hxB : x ∉ N A),
        (col x).val = (g ⟨x, by simp [V, hx, hxB]⟩).val := by
      intro x hx hxB; simp [col, hx, hxB]
    refine ⟨fun x => col x.1, ?_⟩
    intro x y hxy hc
    simp only at hc
    have hne : x.1 ≠ y.1 := H.ne_of_adj hxy
    by_cases hxA : x.1 ∈ A <;> by_cases hyA : y.1 ∈ A
    · rw [colA _ hxA, colA _ hyA] at hc
      have h1 := freshinj hc
      simp only [Subtype.mk.injEq] at h1
      exact hne h1
    · by_cases hyB : y.1 ∈ N A
      · rw [colA _ hxA, colB _ hyA hyB] at hc
        have h1 := freshinj hc
        have h2 := hmt ⟨y.1, hyB⟩
        rw [← h1] at h2
        exact h2 ((hH x.1 (hAI hxA) y.1).1 hxy)
      · have h1 := congrArg Fin.val hc
        rw [colA _ hxA, colR _ hyA hyB] at h1
        have := freshge ⟨x.1, hxA⟩; have := (g ⟨y.1, by simp [V, hyA, hyB]⟩).2; omega
    · by_cases hxB : x.1 ∈ N A
      · rw [colB _ hxA hxB, colA _ hyA] at hc
        have h1 := freshinj hc
        have h2 := hmt ⟨x.1, hxB⟩
        rw [h1] at h2
        exact h2 ((hH y.1 (hAI hyA) x.1).1 hxy.symm)
      · have h1 := congrArg Fin.val hc
        rw [colR _ hxA hxB, colA _ hyA] at h1
        have := freshge ⟨y.1, hyA⟩; have := (g ⟨x.1, by simp [V, hxA, hxB]⟩).2; omega
    · by_cases hxB : x.1 ∈ N A <;> by_cases hyB : y.1 ∈ N A
      · rw [colB _ hxA hxB, colB _ hyA hyB] at hc
        have h1 := hm (freshinj hc)
        simp only [Subtype.mk.injEq] at h1
        exact hne h1
      · have h1 := congrArg Fin.val hc
        rw [colB _ hxA hxB, colR _ hyA hyB] at h1
        have := freshge (m ⟨x.1, hxB⟩); have := (g ⟨y.1, by simp [V, hyA, hyB]⟩).2; omega
      · have h1 := congrArg Fin.val hc
        rw [colR _ hxA hxB, colB _ hyA hyB] at h1
        have := freshge (m ⟨y.1, hyB⟩); have := (g ⟨x.1, by simp [V, hxA, hxB]⟩).2; omega
      · have h1 := congrArg Fin.val hc
        rw [colR _ hxA hxB, colR _ hyA hyB] at h1
        exact hg ⟨x.1, by simp [V, hxA, hxB]⟩ ⟨y.1, by simp [V, hyA, hyB]⟩ hxy (Fin.ext h1)
