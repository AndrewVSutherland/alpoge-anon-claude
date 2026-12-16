import P.MilnorWoodMethod.RootMonodromy.BirationalData

noncomputable section

open Set Filter Topology Equiv

namespace Arithmetic.MilnorWood.RootMonodromy
open _root_.Arithmetic.MilnorWood.Order _root_.Arithmetic.MilnorWood.TranspositionSystems

private theorem oneIdentity_327 {k : ℕ} (τ : Perm (Fin k))
    (h : Nat.card (Quot fun v w => τ v = w) = k) : τ = 1 := by
  classical
  let _ : Fintype (Quot fun v w : Fin k => τ v = w) := Fintype.ofFinite _
  have hinj := Finset.inj_on_of_surj_on_of_card_le (s := (Finset.univ : Finset (Fin k)))
    (t := (Finset.univ : Finset (Quot fun v w : Fin k => τ v = w)))
    (fun v _ => Quot.mk _ v) (fun _ _ => Finset.mem_univ _)
    (fun c _ => by obtain ⟨v, rfl⟩ := Quot.exists_rep c; exact ⟨v, Finset.mem_univ _, rfl⟩)
    (by
      simp only [Finset.card_univ, Fintype.card_fin]
      rw [← Nat.card_eq_fintype_card]
      omega)
  exact Equiv.ext fun v => (hinj (Finset.mem_univ (τ v)) (Finset.mem_univ v)
    (Eq.symm (Quot.sound (r := fun v w : Fin k => τ v = w) (a := v) (b := τ v) rfl))).trans (Perm.one_apply v).symm

private theorem pNeSwap {k : ℕ} (τ : Perm (Fin k))
    (h : Nat.card (Quot fun v w => τ v = w) + 1 = k) : ∃ p q, p ≠ q ∧ τ = swap p q := by
  classical
  let _ : Fintype (Quot fun v w : Fin k => τ v = w) := Fintype.ofFinite _
  obtain ⟨p, hp⟩ : ∃ p, τ p ≠ p := by
    by_contra hNeInProof
    push Not at hNeInProof
    have hbij : Function.Bijective (Quot.mk (fun v w : Fin k => τ v = w)) := by
      refine ⟨fun v w hvw => ?_, Quot.mk_surjective⟩
      have hgen := Quot.eqvGen_exact hvw
      clear hvw
      induction hgen with
      | rel x y hxy => rw [← hxy, hNeInProof]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have := Nat.card_eq_of_bijective _ hbij
    rw [Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin] at this
    omega
  have hinj := Finset.inj_on_of_surj_on_of_card_le (s := Finset.univ.erase p)
    (t := (Finset.univ : Finset (Quot fun v w : Fin k => τ v = w)))
    (fun v _ => Quot.mk _ v) (fun _ _ => Finset.mem_univ _)
    (fun c _ => by
      obtain ⟨v, rfl⟩ := Quot.exists_rep c
      by_cases hvImpl : v = p
      · subst hvImpl
        exact ⟨τ v, Finset.mem_erase.2 ⟨hp, Finset.mem_univ _⟩,
          Eq.symm (Quot.sound (r := fun v w : Fin k => τ v = w) (a := v) (b := τ v) rfl)⟩
      · exact ⟨v, Finset.mem_erase.2 ⟨hvImpl, Finset.mem_univ _⟩, rfl⟩)
    (by
      simp only [Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ _)]
      rw [← Nat.card_eq_fintype_card]
      omega)
  have hfix : ∀ w, w ≠ p → τ w ≠ p → τ w = w := fun w hw hInrEqLog =>
    hinj (Finset.mem_erase.2 ⟨hInrEqLog, Finset.mem_univ _⟩) (Finset.mem_erase.2 ⟨hw, Finset.mem_univ _⟩)
      (Eq.symm (Quot.sound (r := fun v w : Fin k => τ v = w) (a := w) (b := τ w) rfl))
  have hq : τ (τ p) = p := by
    by_contra hNeInProof
    exact hp (τ.injective (hfix (τ p) hp hNeInProof))
  refine ⟨p, τ p, hp.symm, Equiv.ext fun w => ?_⟩
  by_cases hw₁ : w = p
  · subst hw₁
    rw [swap_apply_left]
  by_cases hw₂ : w = τ p
  · subst hw₂
    rw [hq, swap_apply_right]
  rw [swap_apply_of_ne_of_ne hw₁ hw₂]
  exact hfix w hw₁ fun hInrEqLog => hw₂ (τ.injective (hInrEqLog.trans hq.symm))

private theorem unfoldPermEq {n : ℕ} (P : Finset (Fin n)) (l : List (Fin n))
    (hl : l.Pairwise (· < ·)) (hm : ∀ i, i ∈ l ↔ i ∈ P) : cardLeAdd P = matrixNeNatAbs l := by
  unfold cardLeAdd
  congr 1
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h₁ h₂ => absurd (h₁.trans h₂) (lt_irrefl _))
    ((List.pairwise_lt_finRange n).filter _) hl ?_
  rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) (hl.imp ne_of_lt)]
  intro a
  simp [hm]

private theorem mulIdentity_80 {n : ℕ} (l₁ l₂ : List (Fin n)) : matrixNeNatAbs (l₁ ++ l₂) = matrixNeNatAbs l₁ * matrixNeNatAbs l₂ := by
  simp [matrixNeNatAbs]

private theorem unionEqMul {n : ℕ} (P Q : Finset (Fin n)) (h : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
    cardLeAdd (P ∪ Q) = cardLeAdd P * cardLeAdd Q := by
  rw [unfoldPermEq (P ∪ Q) ((List.finRange n).filter (· ∈ P) ++ (List.finRange n).filter (· ∈ Q)),
    mulIdentity_80]
  · rfl
  · rw [List.pairwise_append]
    refine ⟨(List.pairwise_lt_finRange n).filter _, (List.pairwise_lt_finRange n).filter _, fun a ha b hb => ?_⟩
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact h a ha.2 b hb.2
  · intro i
    simp

private theorem emptyEqOne {n : ℕ} : cardLeAdd (∅ : Finset (Fin n)) = 1 := by
  exact unfoldPermEq ∅ [] List.Pairwise.nil (by simp)

private theorem genIdentity_26 {n : ℕ} (i : Fin n) : cardLeAdd {i} = gen i := by
  rw [unfoldPermEq {i} [i] (List.pairwise_singleton _ _) (by simp)]
  simp [matrixNeNatAbs]

private def IooIccCondition {k d : ℕ} (u : ComputableIrreducibleCondition k d) (β : ℂ) (a b h h' : ℝ) : Prop :=
  β.re ∈ Ioo a b ∧ β.im ∈ Ioo h h' ∧ ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → CoeffEvalCondition u x t

private theorem factorialBound_5 (F : Set ℝ) (hF : F.Finite) (x : ℝ) :
    ∃ δ > 0, ∀ y ∈ F, |y - x| < δ → y = x := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hF.sdiff (t := {x})).isClosed.isOpen_compl x (by simp)
  refine ⟨δ, hδ, fun y hy hyx => ?_⟩
  by_contra hNeInProof
  exact hball (by simpa [Real.dist_eq] using hyx) ⟨hy, hNeInProof⟩

private theorem mEqN_3 {k d : ℕ} {u : ComputableIrreducibleCondition k d} {β : ℂ} {m n : ℕ} (hm : u.CardConnectedComponentsCondition β m)
    (hn : u.CardConnectedComponentsCondition β n) : m = n := by
  unfold ComputableIrreducibleCondition.CardConnectedComponentsCondition at hm hn
  obtain ⟨r, hr1, hr2Impl⟩ := (hm.and hn).exists
  exact hr1.symm.trans hr2Impl

private theorem oneIdentity_276 {k d : ℕ} (hC : FrameIccCondition) (hk : 0 < k) (S : Frame k d) (u : ComputableIrreducibleCondition k d)
    {a b h : ℝ} (hadm : IntegralIdentityLogCondition u a b h) (transcendentalAlgebraMap_9 : ∀ T : ℂ, ¬(u.F T).Separable → T.re ∈ Icc a b → h < T.im) :
    S.M u a b h = 1 := by
  obtain ⟨g, hg, hgh⟩ := ((S.low u).and (eventually_le_atBot h)).exists
  have hreg : ∀ x ∈ Icc a b, ∀ t ≤ h, CoeffEvalCondition u x t := by
    intro x hx t ht
    by_contra hs
    exact absurd (transcendentalAlgebraMap_9 ⟨x, t⟩ hs hx) (not_lt.2 ht)
  have hadm' : IntegralIdentityLogCondition u a b g := ⟨hadm.1, hadm.2.1, fun x hx => hreg x hx g hgh⟩
  rw [(hC k d S u a b g hk hadm').2.1 h hgh (fun x hx t ht => hreg x hx t ht.2)]
  exact hg a b hadm'

private theorem mvPolynomialNeAeval_11 {k d : ℕ} (u : ComputableIrreducibleCondition k d) (hfin : {T | ¬(u.F T).Separable}.Finite) (β : ℂ) :
    ∃ a b h h', IooIccCondition u β a b h h' := by
  obtain ⟨δ₁, hδ₁, hg₁⟩ := factorialBound_5 (Complex.re '' {T | ¬(u.F T).Separable}) (hfin.image _) β.re
  obtain ⟨δ₂, hδ₂, hg₂⟩ := factorialBound_5 (Complex.im '' ({T | ¬(u.F T).Separable} ∩ {T | T.re = β.re}))
    ((hfin.inter_of_left _).image _) β.im
  refine ⟨β.re - δ₁ / 2, β.re + δ₁ / 2, β.im - δ₂ / 2, β.im + δ₂ / 2,
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩⟩
  intro x hx t ht
  by_contra hs
  have hxr : x = β.re :=
    hg₁ x ⟨⟨x, t⟩, hs, rfl⟩ (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
  rcases ht with hNeInProof | ⟨ht, htne⟩
  · exact hNeInProof hxr
  · exact htne (hg₂ t ⟨⟨x, t⟩, ⟨hs, hxr⟩, rfl⟩ (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]))

private theorem inrInl_50 {k d : ℕ} {u : ComputableIrreducibleCondition k d} {β : ℂ} {a b h h' : ℝ} (hi : IooIccCondition u β a b h h')
    {x t : ℝ} (hx : x ∈ Icc a b) (ht : t ∈ Icc h h') (hNeInProof : t ≠ β.im) : CoeffEvalCondition u x t :=
  hi.2.2 x hx t (by
    by_cases hxr : x = β.re
    · exact Or.inr ⟨ht, hNeInProof⟩
    · exact Or.inl hxr)

private theorem inlHc {k d : ℕ} {u : ComputableIrreducibleCondition k d} {β : ℂ} {a b h h' : ℝ} (hi : IooIccCondition u β a b h h')
    {c c' t : ℝ} (hc : c ∈ Icc a b) (hc' : c' ∈ Icc a b) (hcc : c ≤ c') (hcrImpl : c ≠ β.re) (hNeInProof_11 : c' ≠ β.re)
    (ht : t ∈ Icc h h') (hNeInProof : t ≠ β.im) : IntegralIdentityLogCondition u c c' t :=
  ⟨hcc, fun s => ⟨hi.2.2 c hc s (Or.inl hcrImpl), hi.2.2 c' hc' s (Or.inl hNeInProof_11)⟩,
    fun x hx => inrInl_50 (x := x) hi ⟨hc.1.trans hx.1, hx.2.trans hc'.2⟩ ht hNeInProof⟩

private theorem mulIdentity_787 {k d : ℕ} (hC : FrameIccCondition) (hk : 0 < k) (S : Frame k d) (u : ComputableIrreducibleCondition k d)
    {β : ℂ} {a b h h' a' b' g g' : ℝ} (hi : IooIccCondition u β a b h h') (hi' : IooIccCondition u β a' b' g g')
    (ha : a ≤ a') (hb : b' ≤ b) (hh : h ≤ g) (hh' : g' ≤ h') :
    S.M u a b h' * (S.M u a b h)⁻¹ = S.M u a' b' g' * (S.M u a' b' g)⁻¹ := by
  have hA : a ∈ Icc a b := ⟨le_rfl, by linarith [hi.1.1, hi.1.2]⟩
  have hB : b ∈ Icc a b := ⟨by linarith [hi.1.1, hi.1.2], le_rfl⟩
  have hA' : a' ∈ Icc a b := ⟨ha, by linarith [hi'.1.1, hi'.1.2]⟩
  have hB' : b' ∈ Icc a b := ⟨by linarith [hi'.1.1, hi'.1.2], hb⟩
  have hg : g ∈ Icc h h' := ⟨hh, by linarith [hi'.2.1.1, hi'.2.1.2]⟩
  have hg' : g' ∈ Icc h h' := ⟨by linarith [hi'.2.1.1, hi'.2.1.2], hh'⟩
  have hv₁ : S.M u a b g = S.M u a b h :=
    (hC k d S u a b h hk (inlHc hi hA hB hA.2 hi.1.1.ne hi.1.2.ne'
      ⟨le_rfl, by linarith [hi.2.1.1, hi.2.1.2]⟩ hi.2.1.1.ne)).2.1 g hh
      (fun x hx t ht => inrInl_50 hi hx ⟨ht.1, ht.2.trans hg.2⟩ (lt_of_le_of_lt ht.2 hi'.2.1.1).ne)
  have hv₂ : S.M u a b h' = S.M u a b g' :=
    (hC k d S u a b g' hk (inlHc hi hA hB hA.2 hi.1.1.ne hi.1.2.ne' hg'
      hi'.2.1.2.ne')).2.1 h' hh'
      (fun x hx t ht => inrInl_50 hi hx ⟨hg'.1.trans ht.1, ht.2⟩ (lt_of_lt_of_le hi'.2.1.2 ht.1).ne')
  have hcomp : ∀ t ∈ Icc h h', t ≠ β.im → S.M u a b t = S.M u a' b' t := by
    intro t ht hNeInProof
    have hab' : a' ≤ b' := by linarith [hi'.1.1, hi'.1.2]
    have e₁ := (hC k d S u a a' t hk (inlHc hi hA hA' ha hi.1.1.ne hi'.1.1.ne ht hNeInProof)).1 b'
      (inlHc hi hA' hB' hab' hi'.1.1.ne hi'.1.2.ne' ht hNeInProof)
    have e₂ := (hC k d S u a b' t hk (inlHc hi hA hB' (ha.trans hab') hi.1.1.ne hi'.1.2.ne' ht hNeInProof)).1 b
      (inlHc hi hB' hB hb hi'.1.2.ne' hi.1.2.ne' ht hNeInProof)
    have o₁ : S.M u a a' t = 1 :=
      oneIdentity_276 hC hk S u (inlHc hi hA hA' ha hi.1.1.ne hi'.1.1.ne ht hNeInProof)
        fun T hs hT => absurd (hi.2.2 T.re ⟨hT.1, hT.2.trans hA'.2⟩ T.im
          (Or.inl (lt_of_le_of_lt hT.2 hi'.1.1).ne)) hs
    have o₂ : S.M u b' b t = 1 :=
      oneIdentity_276 hC hk S u (inlHc hi hB' hB hb hi'.1.2.ne' hi.1.2.ne' ht hNeInProof)
        fun T hs hT => absurd (hi.2.2 T.re ⟨hB'.1.trans hT.1, hT.2⟩ T.im
          (Or.inl (lt_of_lt_of_le hi'.1.2 hT.1).ne')) hs
    rw [e₂, e₁, o₁, o₂, one_mul, mul_one]
  rw [hv₂, ← hv₁, hcomp g hg hi'.2.1.1.ne, hcomp g' hg' hi'.2.1.2.ne']

private theorem mulIdentity_1447 {k d : ℕ} (hC : FrameIccCondition) (hk : 0 < k) (S : Frame k d) (u : ComputableIrreducibleCondition k d)
    {β : ℂ} {a b h h' a₂ b₂ h₂ h₂' : ℝ} (hi₁ : IooIccCondition u β a b h h') (hi₂ : IooIccCondition u β a₂ b₂ h₂ h₂') :
    S.M u a b h' * (S.M u a b h)⁻¹ = S.M u a₂ b₂ h₂' * (S.M u a₂ b₂ h₂)⁻¹ := by
  have hi₃ : IooIccCondition u β (max a a₂) (min b b₂) (max h h₂) (min h' h₂') := by
    refine ⟨⟨max_lt hi₁.1.1 hi₂.1.1, lt_min hi₁.1.2 hi₂.1.2⟩, ⟨max_lt hi₁.2.1.1 hi₂.2.1.1,
      lt_min hi₁.2.1.2 hi₂.2.1.2⟩, fun x hx t ht => hi₁.2.2 x ⟨(le_max_left _ _).trans hx.1,
        hx.2.trans (min_le_left _ _)⟩ t ?_⟩
    rcases ht with hNeInProof | ⟨ht, htne⟩
    · exact Or.inl hNeInProof
    · exact Or.inr ⟨⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩, htne⟩
  rw [mulIdentity_787 hC hk S u hi₁ hi₃ (le_max_left _ _) (min_le_left _ _) (le_max_left _ _) (min_le_left _ _),
    mulIdentity_787 hC hk S u hi₂ hi₃ (le_max_right _ _) (min_le_right _ _) (le_max_right _ _)
      (min_le_right _ _)]

private theorem iooIdentity_2 {k d : ℕ} (hW : ForAllDataGenCondition) (hC : FrameIccCondition) (hk : 0 < k) (R : LamCountableCondition (d + 2))
    (S : Frame k (d + 2)) (u : ValuationCondition k (d + 2)) (ε : Fin (d + 2) → Sym2 (Fin k))
    (oneLeExpExp : ∀ i, ¬(u.1.F (R.y u.aevalIdentity_17 i)).Separable)
    (hε : ∀ i a b h h', IooIccCondition u.1 (R.y u.aevalIdentity_17 i) a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = matrixGeneralLinearGroup (ε i))
    (honeImpl : ∀ β : ℂ, (∀ i, β ≠ R.y u.aevalIdentity_17 i) → ∀ a b h h', IooIccCondition u.1 β a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = 1)
    (hfin : {T | ¬(u.1.F T).Separable}.Finite) {a b x h : ℝ} (hadm : IntegralIdentityLogCondition u.1 a b h) (hx : x ∈ Ioo a b)
    (hcol : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∈ Icc a b → T.re = x) (v : Fin k) :
    S.M u.1 a b h v = subalgebraMatrixInl ε v (cardLeAdd (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) := by
  have hQuot_3 : ∀ w, subalgebraMatrixInl ε w 1 = w := fun w => (hW d (Fin k) ε w).2.1
  have hMulIdentity_500 : ∀ w g g', subalgebraMatrixInl ε w (g * g') = subalgebraMatrixInl ε (subalgebraMatrixInl ε w g) g' :=
    fun w g g' => (((hW d (Fin k) ε w).2.2.2.2 g).1 g').1
  have hGenIdentity_6 : ∀ w i, subalgebraMatrixInl ε w (gen i) = matrixGeneralLinearGroup (ε i) w := fun w i => ((hW d (Fin k) ε w).2.2.2.1 i).1
  have hinj : Function.Injective (R.y u.aevalIdentity_17) := fun i j hij =>
    (R.sorted u.aevalIdentity_17).injective (by simp [hij])
  have hlt : ∀ i j, (R.y u.aevalIdentity_17 i).re = (R.y u.aevalIdentity_17 j).re → (R.y u.aevalIdentity_17 i).im < (R.y u.aevalIdentity_17 j).im →
      i < j := fun i j hreImpl himImpl =>
    (R.sorted u.aevalIdentity_17).lt_iff_lt.1 (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨hreImpl, himImpl⟩))
  have hmem : ∀ i (O : Set ℂ), i ∈ R.at u O ↔ R.y u.aevalIdentity_17 i ∈ O := fun i O => by simp [LamCountableCondition.at]
  have jInvInProof_2 : ∀ T : ℂ, CoeffEvalCondition u.1 T.re T.im ↔ (u.1.F T).Separable := fun T => by
    simp only [CoeffEvalCondition, Complex.eta]
  have hAevalIdentityIdentity_20 : ∀ i, (R.y u.aevalIdentity_17 i).re ∈ Ioo a b → (R.y u.aevalIdentity_17 i).re = x :=
    fun i hi => hcol _ (oneLeExpExp i) (Ioo_subset_Icc_self hi)
  suffices H : ∀ n : ℕ, ∀ h : ℝ, IntegralIdentityLogCondition u.1 a b h →
      {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < h}.ncard = n →
      ∀ v, S.M u.1 a b h v = subalgebraMatrixInl ε v (cardLeAdd (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) from
    H _ h hadm rfl v
  intro n
  induction n with
  | zero =>
    intro h hadm hn v
    have connectedComponentInInProof_3 : {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < h}.Finite := hfin.subset fun T hT => hT.1
    have hemp := (Set.ncard_eq_zero connectedComponentInInProof_3).1 hn
    have hnot : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re = x → ¬T.im < h := fun T hT hx' himImpl => by
      have : T ∈ {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < h} := ⟨hT, hx', himImpl⟩
      rw [hemp] at this
      exact this
    have transcendentalAlgebraMap_9 : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∈ Icc a b → h < T.im := by
      intro T hT hreImpl
      have hx' := hcol T hT hreImpl
      rcases lt_trichotomy T.im h with hl | he | hg
      · exact absurd hl (hnot T hT hx')
      · have hr := hadm.2.2 T.re hreImpl
        rw [← he, jInvInProof_2] at hr
        exact absurd hr hT
      · exact hg
    rw [oneIdentity_276 hC hk S u.1 hadm transcendentalAlgebraMap_9]
    have hP : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} = ∅ := by
      ext i
      simp only [hmem, Finset.notMem_empty, iff_false, mem_ofPred_eq, not_and]
      exact fun hi => hnot _ (oneLeExpExp i) (hAevalIdentityIdentity_20 i hi)
    rw [hP, emptyEqOne, hQuot_3]
    rfl
  | succ n ih =>
    intro h hadm hn v
    set C := {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < h} with hCdef
    have connectedComponentInInProof_3 : C.Finite := hfin.subset fun T hT => hT.1
    have hCne : C.Nonempty := by
      rw [← Set.ncard_pos connectedComponentInInProof_3, hn]
      omega
    obtain ⟨β, hScEqHR, hExistsMaximalSupportNonempty⟩ := connectedComponentInInProof_3.toFinset.exists_max_image Complex.im (by simpa using hCne)
    rw [Set.Finite.mem_toFinset] at hScEqHR
    have hQuot_9 : ∀ T ∈ C, T.im ≤ β.im := fun T hT => hExistsMaximalSupportNonempty T (by simpa using hT)
    obtain ⟨hSStrictBound, hQuot_15, formHeightInProof_10⟩ := hScEqHR
    obtain ⟨δ, hδ, hMatrixBound⟩ := factorialBound_5 (Complex.im '' {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x})
      ((hfin.subset fun T hT => hT.1).image _) β.im
    set g := β.im - δ / 2 with hg
    have hHIdentity : g < β.im := by linarith
    have hbelow : ∀ T ∈ C, T ≠ β → T.im < g := by
      intro T hT hNeInProof
      by_contra hgeImpl
      push Not at hgeImpl
      have hle := hQuot_9 T hT
      have heq : T.im = β.im := hMatrixBound _ ⟨T, ⟨hT.1, hT.2.1⟩, rfl⟩ (by rw [abs_lt]; constructor <;> linarith)
      exact hNeInProof (Complex.ext (by rw [hT.2.1, hQuot_15]) heq)
    have hiso : IooIccCondition u.1 β a b g h := by
      refine ⟨by rw [hQuot_15]; exact hx, ⟨hHIdentity, formHeightInProof_10⟩, fun x' hx' t ht => ?_⟩
      by_contra hs
      have hs' : ¬(u.1.F ⟨x', t⟩).Separable := hs
      have hxx : x' = x := hcol ⟨x', t⟩ hs' hx'
      rcases ht with ht | ⟨⟨eqnCutSubIff, intermediateFieldAdjoin_53⟩, hSubEqBy⟩
      · exact ht (hxx.trans hQuot_15.symm)
      · rcases intermediateFieldAdjoin_53.lt_or_eq with intermediateFieldAdjoin_53 | intermediateFieldAdjoin_53
        · have hTsubC : (⟨x', t⟩ : ℂ) ∈ C := ⟨hs', hxx, intermediateFieldAdjoin_53⟩
          have := hbelow _ hTsubC (fun he => hSubEqBy (by rw [← he]; rfl))
          exact absurd eqnCutSubIff (not_le.2 this)
        · subst intermediateFieldAdjoin_53
          exact hs (hadm.2.2 x' hx')
    have hByIdentity_402 : IntegralIdentityLogCondition u.1 a b g := by
      refine ⟨hadm.1, hadm.2.1, fun x' hx' => ?_⟩
      by_contra hs
      have hs' : ¬(u.1.F ⟨x', g⟩).Separable := hs
      have hxx : x' = x := hcol ⟨x', g⟩ hs' hx'
      have := hMatrixBound g ⟨⟨x', g⟩, ⟨hs', hxx⟩, rfl⟩ (by rw [abs_lt]; constructor <;> linarith)
      linarith
    have hExpSymNonneg : {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < g} = C \ {β} := by
      ext T
      simp only [mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff, hCdef]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2, by linarith⟩, fun he => by rw [he] at h3; linarith⟩
      · rintro ⟨hT, hNeInProof⟩
        exact ⟨hT.1, hT.2.1, hbelow T hT hNeInProof⟩
    have hng : {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < g}.ncard = n := by
      rw [hExpSymNonneg, Set.ncard_sdiff_singleton_of_mem (show β ∈ C from ⟨hSStrictBound, hQuot_15, formHeightInProof_10⟩), hn]
      simp
    have hQuot := ih g hByIdentity_402 hng
    have hValuePos_36 : S.M u.1 a b h = (S.M u.1 a b h * (S.M u.1 a b g)⁻¹) * S.M u.1 a b g :=
      (inv_mul_cancel_right _ _).symm
    have hsplit : ∀ j, R.y u.aevalIdentity_17 j ∈ {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h} ↔
        R.y u.aevalIdentity_17 j ∈ {T : ℂ | T.re ∈ Ioo a b ∧ T.im < g} ∨ R.y u.aevalIdentity_17 j = β := by
      intro j
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨hreImpl, himImpl⟩
        by_cases hj : R.y u.aevalIdentity_17 j = β
        · exact Or.inr hj
        · exact Or.inl ⟨hreImpl, hbelow _ ⟨oneLeExpExp j, hAevalIdentityIdentity_20 j hreImpl, himImpl⟩ hj⟩
      · rintro (⟨hreImpl, himImpl⟩ | hj)
        · exact ⟨hreImpl, by linarith⟩
        · rw [hj, hQuot_15]
          exact ⟨hx, formHeightInProof_10⟩
    by_cases hAevalIdentityIdentity_7 : ∃ i, β = R.y u.aevalIdentity_17 i
    · obtain ⟨i, hi⟩ := hAevalIdentityIdentity_7
      have hτ := hε i a b g h (hi ▸ hiso)
      have houseInProof_7 : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} =
          R.at u {T | T.re ∈ Ioo a b ∧ T.im < g} ∪ {i} := by
        ext j
        rw [Finset.mem_union, Finset.mem_singleton, hmem, hmem, hsplit, hi]
        exact or_congr Iff.rfl hinj.eq_iff
      have hordImpl : ∀ p ∈ R.at u {T | T.re ∈ Ioo a b ∧ T.im < g}, ∀ q ∈ ({i} : Finset (Fin (d + 2))), p < q := by
        intro p hp q hq
        rw [Finset.mem_singleton] at hq
        subst hq
        rw [hmem] at hp
        apply hlt
        · rw [hAevalIdentityIdentity_20 p hp.1, ← hi, hQuot_15]
        · rw [← hi]
          linarith [hp.2]
      rw [hValuePos_36, Perm.mul_apply, hτ, hQuot, houseInProof_7, unionEqMul _ _ hordImpl, genIdentity_26, hMulIdentity_500, hGenIdentity_6]
    · push Not at hAevalIdentityIdentity_7
      have hτ := honeImpl β hAevalIdentityIdentity_7 a b g h hiso
      have houseInProof_7 : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} = R.at u {T | T.re ∈ Ioo a b ∧ T.im < g} := by
        ext j
        rw [hmem, hmem, hsplit]
        exact or_iff_left (fun hj => hAevalIdentityIdentity_7 j hj.symm)
      rw [hValuePos_36, hτ, one_mul, hQuot, houseInProof_7]

private theorem iooIdentity_4 {k d : ℕ} (hW : ForAllDataGenCondition) (hC : FrameIccCondition) (hk : 0 < k) (R : LamCountableCondition (d + 2))
    (S : Frame k (d + 2)) (u : ValuationCondition k (d + 2)) (ε : Fin (d + 2) → Sym2 (Fin k))
    (oneLeExpExp : ∀ i, ¬(u.1.F (R.y u.aevalIdentity_17 i)).Separable)
    (hε : ∀ i a b h h', IooIccCondition u.1 (R.y u.aevalIdentity_17 i) a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = matrixGeneralLinearGroup (ε i))
    (honeImpl : ∀ β : ℂ, (∀ i, β ≠ R.y u.aevalIdentity_17 i) → ∀ a b h h', IooIccCondition u.1 β a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = 1)
    (hfin : {T | ¬(u.1.F T).Separable}.Finite) {a b h : ℝ} (hadm : IntegralIdentityLogCondition u.1 a b h) (v : Fin k) :
    S.M u.1 a b h v = subalgebraMatrixInl ε v (cardLeAdd (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) := by
  have hspImpl : ∀ T : ℂ, ¬(u.1.F T).Separable → ∀ x t : ℝ, x = T.re → t = T.im → ¬CoeffEvalCondition u.1 x t := by
    rintro T hT x t rfl rfl hr
    exact hT (by simpa [CoeffEvalCondition] using hr)
  have hSupportGtLog_2 : ∀ b : ℝ, {x | x ∈ Ioo a b ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x}.Finite := fun b =>
    (hfin.image Complex.re).subset (by rintro x ⟨-, T, hT, rfl⟩; exact ⟨T, hT, rfl⟩)
  suffices H : ∀ n : ℕ, ∀ b, IntegralIdentityLogCondition u.1 a b h →
      {x | x ∈ Ioo a b ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x}.ncard = n →
      ∀ v, S.M u.1 a b h v = subalgebraMatrixInl ε v (cardLeAdd (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) from
    H _ b hadm rfl v
  intro n
  induction n with
  | zero =>
    intro b hadm hn v
    have hempty := (Set.ncard_eq_zero (hSupportGtLog_2 b)).1 hn
    have hnone : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∉ Ioo a b := fun T hT hx =>
      (Set.eq_empty_iff_forall_notMem.1 hempty) T.re ⟨hx, T, hT, rfl⟩
    have hM : S.M u.1 a b h = 1 := by
      apply oneIdentity_276 hC hk S u.1 hadm
      intro T hT hx
      exfalso
      rcases eq_or_lt_of_le hx.1 with h1 | h1
      · exact hspImpl T hT a T.im h1 rfl (hadm.2.1 T.im).1
      rcases eq_or_lt_of_le hx.2 with h2 | h2
      · exact hspImpl T hT b T.im h2.symm rfl (hadm.2.1 T.im).2
      exact hnone T hT ⟨h1, h2⟩
    have hP : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} = ∅ := by
      ext i
      simp only [LamCountableCondition.at, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        mem_ofPred_eq]
      exact fun hi => hnone _ (oneLeExpExp i) hi.1
    rw [hM, hP, emptyEqOne, (hW d (Fin k) ε v).2.1]
    rfl
  | succ n ih =>
    intro b hadm hn v
    have hNeInProof : {x | x ∈ Ioo a b ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x}.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨x, hAddLeX, hExistsMaxImage_3⟩ := Set.exists_max_image _ id (hSupportGtLog_2 b) hNeInProof
    have hxab : x ∈ Ioo a b := hAddLeX.1
    obtain ⟨δ, hδ, hMatrixBound⟩ := factorialBound_5 (Complex.re '' {T | ¬(u.1.F T).Separable}) (hfin.image _) x
    set c := x - min δ (x - a) / 2 with hc
    have hm1 := min_le_left δ (x - a)
    have hm2Impl := min_le_right δ (x - a)
    have hMBound : 0 < min δ (x - a) := lt_min hδ (by linarith [hxab.1])
    have hac : a < c := by linarith
    have hcx : c < x := by linarith
    have hSeparable : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ≠ c := by
      intro T hT he
      have := hMatrixBound T.re ⟨T, hT, rfl⟩ (by rw [he, abs_lt]; constructor <;> linarith)
      linarith
    have hCountIdentity_3 : ∀ t, CoeffEvalCondition u.1 c t := fun t => by
      by_contra hr
      exact hSeparable ⟨c, t⟩ hr rfl
    have hadm₁ : IntegralIdentityLogCondition u.1 a c h := ⟨hac.le, fun t => ⟨(hadm.2.1 t).1, hCountIdentity_3 t⟩,
      fun x' hx' => hadm.2.2 x' ⟨hx'.1, hx'.2.trans (hcx.le.trans hxab.2.le)⟩⟩
    have hadm₂ : IntegralIdentityLogCondition u.1 c b h := ⟨(hcx.trans hxab.2).le, fun t => ⟨hCountIdentity_3 t, (hadm.2.1 t).2⟩,
      fun x' hx' => hadm.2.2 x' ⟨hac.le.trans hx'.1, hx'.2⟩⟩
    have hcomp : S.M u.1 a b h = S.M u.1 c b h * S.M u.1 a c h :=
      (hC k (d + 2) S u.1 a c h hk hadm₁).1 b hadm₂
    have hcol : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∈ Icc c b → T.re = x := by
      intro T hT hreImpl
      have hHB'XIdentity : T.re ≠ b := fun he => hspImpl T hT b T.im he.symm rfl (hadm.2.1 T.im).2
      have hle : T.re ≤ x := hExistsMaxImage_3 _ ⟨⟨hac.trans_le hreImpl.1, lt_of_le_of_ne hreImpl.2 hHB'XIdentity⟩, T, hT, rfl⟩
      exact hMatrixBound T.re ⟨T, hT, rfl⟩ (by rw [abs_lt]; constructor <;> linarith [hreImpl.1])
    have hsetImpl : {x' | x' ∈ Ioo a c ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x'} =
        {x' | x' ∈ Ioo a b ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x'} \ {x} := by
      ext y
      simp only [mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff, mem_Ioo]
      constructor
      · rintro ⟨hy, hT⟩
        exact ⟨⟨⟨hy.1, by linarith [hxab.2]⟩, hT⟩, by linarith⟩
      · rintro ⟨⟨hy, T, hT, rfl⟩, hNeInProof⟩
        refine ⟨⟨hy.1, ?_⟩, T, hT, rfl⟩
        by_contra hcyImpl
        replace hcyImpl := not_lt.1 hcyImpl
        have hle : T.re ≤ x := hExistsMaxImage_3 _ ⟨hy, T, hT, rfl⟩
        exact hNeInProof (hMatrixBound _ ⟨T, hT, rfl⟩ (by rw [abs_lt]; constructor <;> linarith))
    have hnc : {x' | x' ∈ Ioo a c ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x'}.ncard = n := by
      rw [hsetImpl, Set.ncard_sdiff_singleton_of_mem hAddLeX, hn]
      rfl
    have hsplit : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} =
        R.at u {T | T.re ∈ Ioo a c ∧ T.im < h} ∪ R.at u {T | T.re ∈ Ioo c b ∧ T.im < h} := by
      ext i
      simp only [LamCountableCondition.at, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq,
        mem_Ioo]
      have hNeInProof := hSeparable _ (oneLeExpExp i)
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rcases lt_or_gt_of_ne hNeInProof with h4 | h4
        · exact Or.inl ⟨⟨h1, h4⟩, h3⟩
        · exact Or.inr ⟨⟨h4, h2⟩, h3⟩
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨⟨h1, h2.trans (hcx.trans hxab.2)⟩, h3⟩
        · exact ⟨⟨hac.trans h1, h2⟩, h3⟩
    have hlt : ∀ p ∈ R.at u {T | T.re ∈ Ioo a c ∧ T.im < h}, ∀ q ∈ R.at u {T | T.re ∈ Ioo c b ∧ T.im < h},
        p < q := by
      intro p hp q hq
      simp only [LamCountableCondition.at, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq, mem_Ioo] at hp hq
      apply (R.sorted u.aevalIdentity_17).lt_iff_lt.1
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (hp.1.2.trans hq.1.1))
    rw [hcomp, Perm.mul_apply, ih c hadm₁ hnc v,
      iooIdentity_2 hW hC hk R S u ε oneLeExpExp hε honeImpl hfin hadm₂ ⟨hcx, hxab.2⟩ hcol, hsplit, unionEqMul _ _ hlt,
      (((hW d (Fin k) ε v).2.2.2.2 _).1 _).1]

theorem separableHprod : ArithmeticCondition_345 := by
  intro hP hPl hC hO k d R S u hk
  have hW : ForAllDataGenCondition := hP.cardEqPos
  have hU := (hPl k (d + 2) hk).2.2 u.1
  have hfin : {T | ¬(u.1.F T).Separable}.Finite := hU.2.1
  have hsep : ∀ β, (u.1.F β).Separable → u.1.CardConnectedComponentsCondition β k := hU.2.2.2.1
  have hprodImpl : orderEqLeadingCoeff u.1.2 = ∏ i, (Polynomial.X - Polynomial.C (R.y u.aevalIdentity_17 i)) := R.prod u.aevalIdentity_17
  have hmult : ∀ i, (orderEqLeadingCoeff u.1.2).rootMultiplicity (R.y u.aevalIdentity_17 i) = 1 := by
    intro i
    have hr : (orderEqLeadingCoeff u.1.2).IsRoot (R.y u.aevalIdentity_17 i) := by
      rw [hprodImpl, Polynomial.IsRoot, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have h1 := (Polynomial.rootMultiplicity_pos u.2.2.ne_zero).2 hr
    have h2 := Polynomial.rootMultiplicity_le_one_of_separable u.2.2 (R.y u.aevalIdentity_17 i)
    omega
  have hRootMultiplicityIdentity : ∀ β : ℂ, (∀ i, β ≠ R.y u.aevalIdentity_17 i) → (orderEqLeadingCoeff u.1.2).rootMultiplicity β = 0 := by
    intro β hβ
    apply Polynomial.rootMultiplicity_eq_zero
    rw [hprodImpl, Polynomial.IsRoot, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa [sub_eq_zero] using hβ i
  have oneLeExpExp : ∀ i, ¬(u.1.F (R.y u.aevalIdentity_17 i)).Separable := by
    intro i hs
    obtain ⟨n, hn, hsum⟩ := u.2.1 (R.y u.aevalIdentity_17 i)
    have := mEqN_3 hn (hsep _ hs)
    rw [hmult i] at hsum
    omega
  have hnon : ∀ β : ℂ, (∀ i, β ≠ R.y u.aevalIdentity_17 i) → u.1.CardConnectedComponentsCondition β k := by
    intro β hβ
    by_cases hs : (u.1.F β).Separable
    · exact hsep β hs
    · obtain ⟨n, hn, hsum⟩ := u.2.1 β
      rw [hRootMultiplicityIdentity β hβ] at hsum
      simpa [← hsum] using hn
  have hbrImpl : ∀ β a b h h', IooIccCondition u.1 β a b h h' →
      u.1.CardConnectedComponentsCondition β (Nat.card (Quot fun v w => (S.M u.1 a b h' * (S.M u.1 a b h)⁻¹) v = w)) :=
    fun β a b h h' hi => (hO k (d + 2) S u.1 a b h h' β hk hi.1 hi.2.1 hi.2.2).1
  have honeImpl : ∀ β : ℂ, (∀ i, β ≠ R.y u.aevalIdentity_17 i) → ∀ a b h h', IooIccCondition u.1 β a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = 1 := fun β hβ a b h h' hi =>
    oneIdentity_327 _ (mEqN_3 (hbrImpl β a b h h' hi) (hnon β hβ))
  have hkeyImpl : ∀ i, ∃ e : Sym2 (Fin k), ¬e.IsDiag ∧ ∀ a b h h', IooIccCondition u.1 (R.y u.aevalIdentity_17 i) a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = matrixGeneralLinearGroup e := by
    intro i
    obtain ⟨a, b, h, h', hi⟩ := mvPolynomialNeAeval_11 u.1 hfin (R.y u.aevalIdentity_17 i)
    obtain ⟨n, hn, hsum⟩ := u.2.1 (R.y u.aevalIdentity_17 i)
    rw [hmult i] at hsum
    have hc := mEqN_3 (hbrImpl _ a b h h' hi) hn
    obtain ⟨p, q, hpq, hτ⟩ :=
      pNeSwap (S.M u.1 a b h' * (S.M u.1 a b h)⁻¹) (by omega)
    refine ⟨s(p, q), by simpa using hpq, fun a₂ b₂ h₂ h₂' hi₂ => ?_⟩
    rw [← mulIdentity_1447 hC hk S u.1 hi hi₂, hτ]
    rfl
  choose ε hdiag hε using hkeyImpl
  refine ⟨ε, ⟨hdiag, ?_⟩, oneLeExpExp, fun a b h v hadm => iooIdentity_4 hW hC hk R S u ε oneLeExpExp hε honeImpl hfin hadm v⟩
  have hinImpl : ∀ᶠ a : ℝ in atTop, ∀ i, |(R.y u.aevalIdentity_17 i).re| < a ∧ (R.y u.aevalIdentity_17 i).im < a :=
    eventually_all.2 fun i => (eventually_gt_atTop _).and (eventually_gt_atTop _)
  obtain ⟨a, ⟨hadm, hcyc⟩, hallImpl⟩ := ((S.top u.1).and hinImpl).exists
  have hM : ∀ v, S.M u.1 (-a) a a v = subalgebraMatrixInl ε v (cardLeAdd Finset.univ) := by
    intro v
    rw [iooIdentity_4 hW hC hk R S u ε oneLeExpExp hε honeImpl hfin hadm v]
    congr 2
    ext i
    have := hallImpl i
    simp only [LamCountableCondition.at, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq, mem_Ioo, iff_true]
    exact ⟨abs_lt.1 this.1, this.2⟩
  have hpowImpl : ∀ (n : ℕ) v, subalgebraMatrixInl ε v (cardLeAdd Finset.univ ^ n) = (S.M u.1 (-a) a a ^ n) v := by
    intro n
    induction n with
    | zero => intro v; simpa using (hW d (Fin k) ε v).2.1
    | succ n ih =>
      intro v
      rw [pow_succ, (((hW d (Fin k) ε v).2.2.2.2 _).1 _).1, ih, ← hM, pow_succ', Perm.mul_apply]
  intro v w
  obtain ⟨n, -, hn⟩ := (hcyc v w).exists_pow_eq'
  exact ⟨n, by rw [hpowImpl, hn]⟩

end Arithmetic.MilnorWood.RootMonodromy
