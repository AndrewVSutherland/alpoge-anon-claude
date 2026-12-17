import P.NumberFieldAbc.RelativeForm.Transfer

noncomputable section
namespace Arithmetic.RelativeForm.ModelInProof
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.One
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Fintype (card)
open ArithmeticVariantsCondition (derivationEqAeval aevalIdentity_44 quotOfSize boundedDegreeMvPolynomial_3
  boundedDegreeMvPolynomial_5 boundedDegreeRename)
open Arithmetic.Variants.Toolkit.ChartSizes
variable {F : Type} [Field F]

namespace MatrixConditionCondition_3

theorem boundedDegreeMvPolynomial_2 (hB : MvPolynomialBoundedDegreeCondition) {τ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial τ ℤ) := by
  simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem boundedDegreeMvPolynomial (hB : MvPolynomialBoundedDegreeCondition) {τ : Type} (i : τ) : Bounded 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ Empty 1 1 0 0).2.2.1 i

theorem boundedDegreeCard (hB : MvPolynomialBoundedDegreeCondition) {τ ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ}
    (M : Matrix ι ι (MvPolynomial τ ℤ)) (h : ∀ i j, Bounded g (M i j)) :
        Bounded (card ι * (g + card ι)) M.det :=
  (hB τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem addBound_195 (N g W D l' : ℕ) :
    arithmeticVariants_2 N g + g + 1 ≤ arithmeticVariants_4 N g W D l' ∧ ∀ n ≤ N, n * (2 * g + n) ≤
        arithmeticVariants_4 N g W D l' := by
  have h1 : arithmeticVariants_2 N g + g + 1 ≤ arithmeticVariants_4 N g W D l' := by
    unfold arithmeticVariants_4
    have := Nat.le_mul_of_pos_left (arithmeticVariants_2 N g + g + 2)
      (by positivity : 0 < 100 * (arithmeticAbelianHeights_6 N W D l' + arithmeticVariants_2 N g + 3) * (N + 1) ^ 2)
    omega
  refine ⟨h1, fun n hn => ?_⟩
  have h2 : n * (2 * g + n) ≤ arithmeticVariants_2 N g := by
    unfold arithmeticVariants_2
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

theorem quotOfSizeAeval (hB : MvPolynomialBoundedDegreeCondition) {τ : Type} {g : ℕ} (w : τ → F) {P : MvPolynomial τ ℤ}
    (hP : Bounded g P) : QuotOfSize g w (aeval w P) :=
  ⟨P, 1, hP, boundedDegreeMvPolynomial_2 hB g, by simp, by simp⟩

theorem quotOfSizeCard (hB : MvPolynomialBoundedDegreeCondition) {τ τ' : Type} {g : ℕ} (w : τ' → F) (f : τ → τ') {y : F}
    (hy : QuotOfSize g (w ∘ f) y) : QuotOfSize g w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨rename f a, rename f b, boundedDegreeRename hB ha f,
      boundedDegreeRename hB hb f, by rwa [aeval_rename],
    by rw [aeval_rename, aeval_rename, hab]⟩

theorem quotOfSize_2 (hB : MvPolynomialBoundedDegreeCondition) {τ : Type} {g : ℕ} {w : τ → F} {y : F}
    (hy : QuotOfSize g w y) (i : τ)
    (hi : w i ≠ 0) : QuotOfSize (g + 1) w (y / w i) := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  refine ⟨a, b * X i, (hB τ τ g (g + 1) a a).1 (by omega) ha,
    (hB τ τ g 1 b (X i)).2.2.2.2.2.2.1 hb ((hB τ τ 1 1 b b).2.2.1 i), ?_, ?_⟩
  · simp [h0, hi]
  · rw [map_mul, aeval_X, ← hab]
    field_simp

variable {σ γ' : Type} [Fintype σ] [DecidableEq σ] {s r r' g : ℕ} (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) {c₀ : 𝓛.γ → F}
  (ε : Fin s ≃ σ) (c' : γ' → F)
  (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F)
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F)

theorem quotOfSizeCard_3 (hB : MvPolynomialBoundedDegreeCondition) (hT : MatrixRelativeInequalityAtCondition) (hS : 𝓛.CardNatAbsCondition g)
    (isIntegralInProof_181 : EtalePointTangentFrames 𝓛 c₀ x V A)
    (hν : ∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) (k : ArithmeticHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') :
    QuotOfSize (arithmeticVariants_2 (card σ + r) g + g + 1) (Sum.elim (Sum.elim c₀ c') x)
      (evalEqUniv (arithmeticRelativeForm ε x V A ν) k) := by
  have hc : Sum.elim c₀ x = Sum.elim (Sum.elim c₀ c') x ∘ Sum.map Sum.inl id := by
    funext k; rcases k with k | l <;> rfl
  have hc' : Sum.elim c' x = Sum.elim (Sum.elim c₀ c') x ∘ Sum.map Sum.inr id := by
    funext k; rcases k with k | l <;> rfl
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩
  · refine quotOfSize hB (g := 1) (by omega) ?_
    exact ⟨X (Sum.inr l), 1, (hB _ Empty 1 1 0 0).2.2.1 _,
        boundedDegreeMvPolynomial_2 hB 1, by simp, by simp [evalEqUniv, arithmeticRelativeForm]⟩
  · have h := (hT σ r g 𝓛 x V A hS isIntegralInProof_181 l).1 (ε a)
    rw [hc] at h
    exact quotOfSize hB (by omega) (quotOfSize_2 hB (quotOfSizeCard hB _ _ h) (Sum.inr l)
        (isIntegralInProof_181.ne_zero l))
  · have h := (hT σ r g 𝓛 x V A hS isIntegralInProof_181 l).2 a
    rw [hc] at h
    exact quotOfSize hB (by omega) (quotOfSize_2 hB (quotOfSizeCard hB _ _ h) (Sum.inr l)
        (isIntegralInProof_181.ne_zero l))
  · have h := hν a l
    rw [hc'] at h
    exact quotOfSize hB (by omega) (quotOfSize_2 hB (quotOfSizeCard hB _ _ h) (Sum.inr l)
        (isIntegralInProof_181.ne_zero l))

omit [DecidableEq σ] in
theorem cardBound_33 (hs : s = card σ) (hs' : 𝓛.s ≤ card σ) (hr' : r' ≤ card σ) :
    card (ArithmeticHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') ≤ 3 * (card σ + r + 1) ^ 2 := by
  simp only [ArithmeticHyperbolicCarrier, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h1 := Nat.mul_le_mul_left (card σ + r) hs'
  have h2 := Nat.mul_le_mul_left (card σ + r) hr'
  subst hs
  nlinarith

omit [DecidableEq σ] in
theorem cardBound_49 (hr' : r' ≤ card σ) :
    card (LeadCarrier (σ ⊕ Fin r) r' r) ≤ (card σ + r) * (card σ + r) + 4 * (card σ + r) + 2 := by
  simp only [LeadCarrier, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  have := Nat.mul_le_mul_left (card σ + r + 1) (show r' + r ≤ card σ + r by omega)
  nlinarith

theorem quotOfSizeCard_5 (hB : MvPolynomialBoundedDegreeCondition) (hT : MatrixRelativeInequalityAtCondition) (hQ : MvPolynomialQuotOfSizeCondition)
    (hS : 𝓛.CardNatAbsCondition g)
    (isIntegralInProof_181 : EtalePointTangentFrames 𝓛 c₀ x V A) (hν : ∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) (hr' : r' ≤ card σ)
    (W D l' b : ℕ)
    {y : F} (P Q : MvPolynomial (ArithmeticHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') ℤ) (hP : Bounded b P)
    (hQb : Bounded b Q)
    (hb : b ≤ arithmeticAbelianHeights_6 (card σ + r) W D l' + arithmeticVariants_2 (card σ + r) g)
    (hyP : y = aeval (evalEqUniv (arithmeticRelativeForm ε x V A ν)) P / aeval (evalEqUniv (arithmeticRelativeForm ε x V A ν)) Q)
    (hy : y ≠ 0) :
    QuotOfSize (arithmeticVariants_4 (card σ + r) g W D l') (Sum.elim (Sum.elim c₀ c') x) y := by
  subst hyP
  have h := hQ hB b (arithmeticVariants_2 (card σ + r) g + g + 1) _ (ArithmeticHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') F
    (Sum.elim (Sum.elim c₀ c') x) (evalEqUniv (arithmeticRelativeForm ε x V A ν)) (rename Sum.inr P) (rename Sum.inr Q)
    (quotOfSizeCard_3 𝓛 ε c' x V A ν hB hT hS isIntegralInProof_181 hν) (boundedDegreeRename hB hP _)
        (boundedDegreeRename hB hQb _)
    (by rw [aeval_rename, Sum.elim_comp_inr]; intro h0; exact hy (by rw [h0, div_zero]))
  rw [aeval_rename, aeval_rename, Sum.elim_comp_inr] at h
  refine quotOfSize hB ?_ h
  have hcard := cardBound_33 𝓛 (by simpa using Fintype.card_congr ε)
    (by simpa using Fintype.card_le_of_embedding 𝓛.e) hr'
  generalize card (ArithmeticHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') = m at hcard
  unfold arithmeticVariants_4
  generalize card σ + r = N at *
  generalize arithmeticAbelianHeights_6 N W D l' = C at *
  generalize arithmeticVariants_2 N g = t at *
  have hM : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : m * (t + g + 1) + 1 ≤ 4 * (N + 1) ^ 2 * (t + g + 2) := by
    have := Nat.mul_le_mul_right (t + g + 1) hcard
    nlinarith
  have h3 : 2 * (b + 1) ≤ 2 * (C + t + 3) := by omega
  calc 2 * (b + 1) * (m * (t + g + 1) + 1) ≤ 2 * (C + t + 3) * (4 * (N + 1) ^ 2 * (t + g + 2)) :=
        Nat.mul_le_mul h3 h2
    _ = 8 * ((C + t + 3) * (N + 1) ^ 2 * (t + g + 2)) := by ring
    _ ≤ 100 * ((C + t + 3) * (N + 1) ^ 2 * (t + g + 2)) := Nat.mul_le_mul_right _ (by omega)
    _ = 100 * (C + t + 3) * (N + 1) ^ 2 * (t + g + 2) := by ring

theorem quotOfSizeCard_4 (hB : MvPolynomialBoundedDegreeCondition) (hT : MatrixRelativeInequalityAtCondition) (hQ : MvPolynomialQuotOfSizeCondition)
    (hN : EtaleCoordinatesEvalIdentity)
    (hC : EtaleCoordinatesCardCondition_2) (hS : 𝓛.CardNatAbsCondition g) (isIntegralInProof_181 : EtalePointTangentFrames 𝓛 c₀ x V A)
    (hν : ∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l))
    (hr' : r' ≤ card σ) (D W l' : ℕ) (κ : EtaleCoordinates σ s 𝓛.s r)
    (hκ : κ.RegularImpl (arithmeticRelativeForm ε x V A ν) W) {y : F}
    (hy0 : y ≠ 0) (hy : y = κ.algebraMapIdentity (arithmeticRelativeForm ε x V A ν) ∨
        (∃ i, y = κ.mvPolynomialInProof_31 (arithmeticRelativeForm ε x V A ν) i) ∨
      y = (κ.mvPolynomialInProof_4 (arithmeticRelativeForm ε x V A ν) D W l').1 / (κ.mvPolynomialInProof_4 (arithmeticRelativeForm ε x V A ν) D W l').2.1 ∨
      ∃ i, y = (κ.evalIdentity_2 (arithmeticRelativeForm ε x V A ν) i).1 / (κ.evalIdentity_2 (arithmeticRelativeForm ε x V A ν) i).2.1) :
    QuotOfSize (arithmeticVariants_4 (card σ + r) g W D l') (Sum.elim (Sum.elim c₀ c') x) y := by
  set z := arithmeticRelativeForm ε x V A ν
  set gen := mvPolynomialInProof_83 (σ ⊕ Fin r) s 𝓛.s r'
  have hgen : gen.map (aeval (evalEqUniv z) : MvPolynomial _ ℤ →ₐ[ℤ] F).toRingHom = z := by
    simp only [gen, PrimeSubfieldCondition.map, mvPolynomialInProof_83, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    rfl
  obtain ⟨h1, h2, h3, h4⟩ := hN σ s 𝓛.s r r' D W l' κ _ F (aeval (evalEqUniv z)).toRingHom gen
  rw [hgen] at h1 h2 h3 h4
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩ :=
    hC hB σ s 𝓛.s r r' D W l' κ (by simpa using Fintype.card_le_of_embedding 𝓛.e) hκ.1
  have key := fun {y : F} P Q hP hQb => quotOfSizeCard_5 𝓛 ε c' x V A ν hB hT hQ hS isIntegralInProof_181 hν hr' W D
      l' _ (y := y)
    P Q hP hQb (Nat.le_add_right _ _)
  rcases hy with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
  · exact key _ 1 b2Impl (boundedDegreeMvPolynomial_2 hB _) (by rw [map_one, div_one]; exact h2) hy0
  · exact key _ 1 (b1Impl i) (boundedDegreeMvPolynomial_2 hB _) (by rw [map_one, div_one]; exact h1 i) hy0
  · exact key _ _ b4Impl pointSubmoduleLePow (by rw [h4]; rfl) hy0
  · exact key _ _ (b3Impl i).1 (b3Impl i).2 (by rw [h3 i]; rfl) hy0

end MatrixConditionCondition_3

open MatrixConditionCondition_3 in
theorem spanHr : MatrixConditionCondition_3 := by
  intro hT hQ hN hC hL hB σ γ' _ _ _ s r r' g D W l' 𝓛 F _ c₀
    ε c' x V A ν span hS isIntegralInProof_181 hr' hν P
  have hs : s = card σ := by simpa using Fintype.card_congr ε
  have hs' : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  obtain ⟨hAddBoundCard, hAddBoundCard_2⟩ := addBound_195 (card σ + r) g W D l'
  set z := arithmeticRelativeForm ε x V A ν with hz
  set w := Sum.elim (Sum.elim c₀ c') x with hw
  have hc : Sum.elim c₀ x = w ∘ Sum.map Sum.inl id := by
    funext k; rcases k with k | l <;> rfl
  have hcR : Sum.elim c₀ (x ∘ Sum.inl) = w ∘ Sum.map Sum.inl Sum.inl := by
    funext k; rcases k with k | l <;> rfl
  have poly : ∀ {n : ℕ} {y : F} (submoduleInProof_12 : MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ), Bounded n submoduleInProof_12 →
      n ≤ arithmeticVariants_4 (card σ + r) g W D l' → y = aeval w submoduleInProof_12 →
          QuotOfSize (arithmeticVariants_4 (card σ + r) g W D l') w y := by
    rintro n y submoduleInProof_12 hP hn rfl
    exact quotOfSize hB hn (quotOfSizeAeval hB w hP)
  classical
  obtain ⟨hfin, hcountImpl⟩ := hL σ s 𝓛.s r W
  let T : EtaleCoordinates σ s 𝓛.s r → Finset F := fun κ => insert (κ.algebraMapIdentity z)
    (insert ((κ.mvPolynomialInProof_4 z D W l').1 / (κ.mvPolynomialInProof_4 z D W l').2.1)
      (Finset.univ.image (κ.mvPolynomialInProof_31 z) ∪ Finset.univ.image fun i =>
          (κ.evalIdentity_2 z i).1 / (κ.evalIdentity_2 z i).2.1))
  let U : Finset F := (Finset.univ.image (evalEqUniv z) ∪ {aeval x (matrixDependent fun i => subst c₀ (𝓛.ρ i)),
      (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
        else derivationInProof_2 c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det,
      (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det}) ∪
          hfin.toFinset.biUnion T
  have hsub : P ⊆ ↑U := by
    rintro y ⟨-, ⟨k, rfl⟩ | rfl | rfl | rfl | ⟨κ, hκ, hy⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨κ, hfin.mem_toFinset.2 hκ.1, ?_⟩)
      rcases hy with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem
              (fun i => (κ.evalIdentity_2 z i).1 / (κ.evalIdentity_2 z i).2.1)
            (Finset.mem_univ i))))
  have isPreconnectedInProof_12 : ∀ κ, (T κ).card ≤ card σ + r + 3 + card (LeadCarrier (σ ⊕ Fin r) r' r) := by
    intro κ
    refine (Finset.card_insert_le _ _).trans ((Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le))))).trans ?_)
    simp only [Finset.card_univ, Fintype.card_fin, hs]
    omega
  have hFc : U.card ≤ card (ArithmeticHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') + 3 +
      hfin.toFinset.card * (card σ + r + 3 + card (LeadCarrier (σ ⊕ Fin r) r' r)) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_le_three))
      (Finset.card_biUnion_le_card_mul _ _ _ fun κ _ => isPreconnectedInProof_12 κ))
  refine ⟨U.finite_toSet.subset hsub, ?_, ?_⟩
  · refine (Set.ncard_le_ncard hsub U.finite_toSet).trans ?_
    rw [Set.ncard_coe_finset]
    refine hFc.trans ?_
    have hK : hfin.toFinset.card ≤ arithmeticVariants_3 (card σ + r) 𝓛.s W := by
      rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcountImpl
    have h1 := cardBound_33 𝓛 hs hs' hr'
    have h2 := cardBound_49 (r := r) hr'
    have h3 : card σ + r + 3 + card (LeadCarrier (σ ⊕ Fin r) r' r) ≤ 8 * (card σ + r + 1) ^ 2 := by
      nlinarith
    have h4 := Nat.mul_le_mul hK h3
    unfold arithmeticVariants_5
    generalize (card σ + r + 1) ^ 2 = M at *
    generalize arithmeticVariants_3 (card σ + r) 𝓛.s W = K at *
    have h5 : 8 * M * (K + 1) = K * (8 * M) + 8 * M := by ring
    have h6Impl : 1 ≤ M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · simp [h] at h3
      · exact h
    omega
  · rintro y ⟨hy0, ⟨k, rfl⟩ | rfl | rfl | rfl | ⟨κ, hκ, hy⟩⟩
    · exact quotOfSize hB hAddBoundCard (quotOfSizeCard_3 𝓛 ε c' x V A ν hB hT hS isIntegralInProof_181 hν k)
    · refine poly (Matrix.of fun i j : Fin r =>
        rename (Sum.map Sum.inl id) (pderiv (Sum.inr (Sum.inr j)) (𝓛.ρ i))).det
        (boundedDegreeCard hB _ fun i j => boundedDegreeRename hB (boundedDegreeMvPolynomial_5 hB (hS.2.2 i) _) _)
        (by simpa using hAddBoundCard_2 r (by omega)) ?_
      rw [matrixDependent, AlgHom.map_det, AlgHom.map_det]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_rename,
          aevalIdentity_44, ← hc]
    · refine poly (Matrix.of fun i j : σ => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
        else rename (Sum.map Sum.inl Sum.inl) (pderiv (Sum.inr j) (𝓛.R i)) :
          Matrix σ σ (MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)).det
        (boundedDegreeCard hB _ fun i j => ?_) (hAddBoundCard_2 _ (by omega)) ?_
      · dsimp only [Matrix.of_apply]
        split_ifs
        · exact boundedDegreeMvPolynomial_2 hB _
        · exact boundedDegreeMvPolynomial_3 hB _
        · exact boundedDegreeRename hB (boundedDegreeMvPolynomial_5 hB (hS.2.1 i) _) _
      · rw [AlgHom.map_det]
        congr 1
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        split_ifs <;> simp [aeval_rename, derivationEqAeval, ← hcR]
    · refine quotOfSizeCard_5 𝓛 ε c' x V A ν hB hT hQ hS isIntegralInProof_181 hν hr' W D l' _
        (Matrix.of fun i j : σ => Sum.elim (fun a => X (Sum.inr (Sum.inr (Sum.inl (Sum.inl i, a)))))
          (fun b => X (Sum.inr (Sum.inr (Sum.inr (Sum.inl i, b))))) (span j) :
            Matrix σ σ (MvPolynomial (ArithmeticHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') ℤ)).det 1
        (boundedDegreeCard hB (g := 1) _ fun i j => ?_) (boundedDegreeMvPolynomial_2 hB _) ?_ ?_ hy0
      · dsimp only [Matrix.of_apply]
        cases span j <;> exact boundedDegreeMvPolynomial hB _
      · have := Nat.mul_le_mul (show card σ ≤ card σ + r + 1 by omega)
          (show 1 + card σ ≤ 2 * g + (card σ + r) + 2 by omega)
        unfold arithmeticVariants_2
        omega
      · rw [map_one, div_one, AlgHom.map_det]
        congr 1
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        cases span j <;> simp [evalEqUniv]
    · exact quotOfSizeCard_4 𝓛 ε c' x V A ν hB hT hQ hN hC hS isIntegralInProof_181 hν hr' D W l' κ hκ hy0 hy

end Arithmetic.RelativeForm.ModelInProof
