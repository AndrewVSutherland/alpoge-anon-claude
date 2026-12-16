module
public import Mathlib.RingTheory.Nullstellensatz
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_8
open MvPolynomial LogForms


section Regular
variable {n E K : Type} [Field E] [Field K] [Algebra E K]

private def ChartAsIdealCondition (ξ : n → K) (y : n → E) (w : K) (v : E) : Prop :=
  ∃ a h : MvPolynomial n E, aeval y h ≠ 0 ∧ w * aeval ξ h = aeval ξ a ∧ v * aeval y h = aeval y a

private theorem aevalInProof_41 (ξ : n → K) (y : n → E) (q : MvPolynomial n E) :
    ChartAsIdealCondition ξ y (aeval ξ q) (aeval y q) :=
  ⟨q, 1, by simp, by simp, by simp⟩

private theorem ChartAsIdealCondition.add {ξ : n → K} {y : n → E} {w₁ w₂ : K} {v₁ v₂ : E} (h₁ : ChartAsIdealCondition ξ y w₁ v₁)
    (h₂ : ChartAsIdealCondition ξ y w₂ v₂) : ChartAsIdealCondition ξ y (w₁ + w₂) (v₁ + v₂) := by
  obtain ⟨a₁, d₁, hd₁, e₁, f₁⟩ := h₁
  obtain ⟨a₂, d₂, hd₂, e₂, f₂⟩ := h₂
  refine ⟨a₁ * d₂ + a₂ * d₁, d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_, ?_⟩
  · simp only [map_add, map_mul]
    linear_combination aeval ξ d₂ * e₁ + aeval ξ d₁ * e₂
  · simp only [map_add, map_mul]
    linear_combination aeval y d₂ * f₁ + aeval y d₁ * f₂

private theorem ChartAsIdealCondition.existsCharZeroIsAlgClosed {ξ : n → K} {y : n → E} {w : K} {v : E} (h : ChartAsIdealCondition ξ y w v) :
    ChartAsIdealCondition ξ y (-w) (-v) := by
  obtain ⟨a, d, hd, e, f⟩ := h
  exact ⟨-a, d, hd, by rw [map_neg, neg_mul, e], by rw [map_neg, neg_mul, f]⟩

private theorem ChartAsIdealCondition.mul {ξ : n → K} {y : n → E} {w₁ w₂ : K} {v₁ v₂ : E} (h₁ : ChartAsIdealCondition ξ y w₁ v₁)
    (h₂ : ChartAsIdealCondition ξ y w₂ v₂) : ChartAsIdealCondition ξ y (w₁ * w₂) (v₁ * v₂) := by
  obtain ⟨a₁, d₁, hd₁, e₁, f₁⟩ := h₁
  obtain ⟨a₂, d₂, hd₂, e₂, f₂⟩ := h₂
  refine ⟨a₁ * a₂, d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_, ?_⟩
  · simp only [map_mul]
    linear_combination w₂ * aeval ξ d₂ * e₁ + aeval ξ a₁ * e₂
  · simp only [map_mul]
    linear_combination v₂ * aeval y d₂ * f₁ + aeval y a₁ * f₂

private theorem ChartAsIdealCondition.fderivIdentity {ξ : n → K} {y : n → E} (hy : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0)
    {w : K} {v : E} (h : ChartAsIdealCondition ξ y w v) (hvImpl : v ≠ 0) : ChartAsIdealCondition ξ y w⁻¹ v⁻¹ := by
  obtain ⟨a, d, hd, e, f⟩ := h
  have ha : aeval y a ≠ 0 := by rw [← f]; exact mul_ne_zero hvImpl hd
  have haK : aeval ξ a ≠ 0 := fun h0 => ha (hy a h0)
  have hw : w ≠ 0 := by
    rintro rfl
    rw [zero_mul] at e
    exact haK e.symm
  exact ⟨d, a, ha, by rw [← e, inv_mul_cancel_left₀ hw], by rw [← f, inv_mul_cancel_left₀ hvImpl]⟩

private theorem aevalInProof_62 {ξ : n → K} {y : n → E} {g : n → K} {u : n → E}
    (hg : ∀ m, ChartAsIdealCondition ξ y (g m) (u m)) (q : MvPolynomial n E) : ChartAsIdealCondition ξ y (aeval g q) (aeval u q) := by
  induction q using MvPolynomial.induction_on with
  | C t => exact ⟨C t, 1, by simp, by simp, by simp⟩
  | add p q hp hq =>
    rw [map_add, map_add]
    exact hp.add hq
  | mul_X p m hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact hp.mul (hg m)

private theorem existsAeval_2 {ξ : n → K} {y : n → E} (D : Derivation E K K)
    (hD : ∀ m, ∃ v, ChartAsIdealCondition ξ y (D (ξ m)) v) (q : MvPolynomial n E) : ∃ v, ChartAsIdealCondition ξ y (D (aeval ξ q)) v := by
  induction q using MvPolynomial.induction_on with
  | C t =>
    refine ⟨0, ?_⟩
    rw [aeval_C, D.map_algebraMap]
    exact ⟨0, 1, by simp, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨v₁, h₁⟩ := hp
    obtain ⟨v₂, h₂⟩ := hq
    exact ⟨v₁ + v₂, by rw [map_add, map_add]; exact h₁.add h₂⟩
  | mul_X p m hp =>
    obtain ⟨v₁, h₁⟩ := hp
    obtain ⟨v₂, h₂⟩ := hD m
    have hX : ChartAsIdealCondition ξ y (ξ m) (y m) := by simpa using aevalInProof_41 ξ y (X m)
    refine ⟨aeval y p * v₂ + y m * v₁, ?_⟩
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact ((aevalInProof_41 ξ y p).mul h₂).add (hX.mul h₁)

private theorem ChartAsIdealCondition.map {ξ : n → K} {y z : n → E} (hy : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0)
    (hz : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval z q = 0) (σ : K →ₐ[E] K)
    (hσ : ∀ m, ChartAsIdealCondition ξ y (σ (ξ m)) (z m)) {w : K} {v : E} (hw : ChartAsIdealCondition ξ z w v) :
    ∃ v', ChartAsIdealCondition ξ y (σ w) v' := by
  obtain ⟨a, d, hd, e, -⟩ := hw
  have hSqrtIdentity : σ (aeval ξ d) ≠ 0 := (map_ne_zero σ).2 fun h0 => hd (hz d h0)
  have hw' : σ w = σ (aeval ξ a) * (σ (aeval ξ d))⁻¹ := by rw [← e, map_mul, mul_inv_cancel_right₀ hSqrtIdentity]
  rw [hw', comp_aeval_apply, comp_aeval_apply]
  exact ⟨_, (aevalInProof_62 hσ a).mul ((aevalInProof_62 hσ d).fderivIdentity hy hd)⟩

private theorem aevalIdentity_40 [Finite n] [IsAlgClosed E] {ξ : n → K} {h : MvPolynomial n E} (hh : aeval ξ h ≠ 0) :
    ∃ y : n → E, (∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0) ∧ aeval y h ≠ 0 := by
  by_contra! H
  apply hh
  have hmem : h ∈ vanishingIdeal E (zeroLocus E (RingHom.ker (aeval ξ : MvPolynomial n E →ₐ[E] K))) :=
    fun y hy => H y fun q hq => hy q (RingHom.mem_ker.2 hq)
  rw [vanishingIdeal_zeroLocus_eq_radical, (RingHom.ker_isPrime _).radical] at hmem
  exact RingHom.mem_ker.1 hmem

private theorem fMemAeval [Finite n] [IsAlgClosed E] {ξ : n → K} {f : K}
    (hf : ∀ y : n → E, (∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0) → ∃ v, ChartAsIdealCondition ξ y f v) :
    f ∈ (aeval ξ : MvPolynomial n E →ₐ[E] K).range := by
  let J : Ideal (MvPolynomial n E) :=
    { carrier := {q | ∃ a, aeval ξ q * f = aeval ξ a}
      add_mem' := fun {p q} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [map_add, map_add, add_mul, ha, hb]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun c {q} ⟨a, ha⟩ => ⟨c * a, by rw [smul_eq_mul, map_mul, map_mul, mul_assoc, ha]⟩ }
  by_cases hJImpl : J = ⊤
  · obtain ⟨a, ha⟩ : (1 : MvPolynomial n E) ∈ J := hJImpl ▸ Submodule.mem_top
    exact ⟨a, by simpa using ha.symm⟩
  · obtain ⟨y, hy⟩ : ∃ y : n → E, ∀ q ∈ J, aeval y q = 0 := by
      by_contra! H
      apply hJImpl
      have h1 : (1 : MvPolynomial n E) ∈ vanishingIdeal E (zeroLocus E J) := fun y hy' => by
        obtain ⟨q, hq, hq0Impl⟩ := H y
        exact absurd (hy' q hq) hq0Impl
      rw [vanishingIdeal_zeroLocus_eq_radical] at h1
      exact Ideal.radical_eq_top.1 ((Ideal.eq_top_iff_one _).2 h1)
    obtain ⟨-, a, d, hd, e, -⟩ := hf y fun q hq => hy q ⟨0, by rw [hq, zero_mul, map_zero]⟩
    exact absurd (hy d ⟨a, by rw [mul_comm]; exact e⟩) hd

end Regular

variable (S : UltrafilterTendstoTendstoCharZero) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

private theorem constEqC_2 (c : S.G.Point S.E) : S.const S.E c = c := by
  have := S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k S.E S.E) (Point.repInProof c)
  simp only [IsScalarTower.toAlgHom_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact Point.SrcCompatAevalIffTgtData.ext this (Point.repInProof c)

private theorem algebraicNumbersEqConj (τ : K ≃ₐ[S.E] K) (D : Derivation S.E K K) :
    ∃ D' : Derivation S.E K K, ∀ t, D' (τ t) = τ (D t) := by
  refine ⟨Derivation.mk' (τ.toLinearMap.comp (D.toLinearMap.comp τ.symm.toLinearMap)) fun a b => ?_, fun t => ?_⟩
  · show τ (D (τ.symm (a * b))) = a • τ (D (τ.symm b)) + b • τ (D (τ.symm a))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]
  · show τ (D (τ.symm (τ t))) = τ (D t)
    rw [AlgEquiv.symm_apply_apply]

private theorem valueIdentity_18 {P : S.G.Point K} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h : S.ω.AevalCondition o ξ)
    (homogeneousInProof_2 : P.SrcCompatAevalIffTgtData ξ) {b : S.G.Point S.E} (τ : K ≃ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b)
    (D D' : Derivation S.E K K) (hD : ∀ t, D' (τ t) = τ (D t)) (a : Fin S.ω.g) :
    S.ω.value a o ξ D' = τ (S.ω.value a o ξ D) := by
  have h1 := S.G.algebraMapIdentity_11 S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) a (D.restrictScalars S.k)
    (D'.restrictScalars S.k) (fun t => hD t) P
  have h2 := congrFun (S.constEqZero_4 D' b) a
  change S.G.natDegreeIdentity S.homogeneous a (D'.restrictScalars S.k) (S.const K b) = 0 at h2
  have e1 := S.G.evalIdentity_11 S.homogeneous a (D'.restrictScalars S.k) homogeneousInProof_2 h
  have e2 := S.G.evalIdentity_11 S.homogeneous a (D.restrictScalars S.k) homogeneousInProof_2 h
  rw [hτ, map_add, h2, add_zero, e1, e2] at h1
  exact h1

private theorem hDValueEq {P : S.G.Point K} {b : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K}
    (hinImpl : S.ω.AevalCondition b ξ) (homogeneousInProof_2 : P.SrcCompatAevalIffTgtData ξ) (hgen : IntermediateField.adjoin S.E (Set.range ξ) = ⊤)
    (D : Derivation S.E K K) (v : Fin S.ω.g → S.E) (hD : S.homogeneousRestrictScalars D P = fun a => algebraMap S.E K (v a))
    {c : S.G.Point S.E} (τ : K ≃ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K c) (w : K) :
    D (τ w) = τ (D w) := by
  obtain ⟨D', hD'⟩ := algebraicNumbersEqConj S τ D
  have hvalImpl : ∀ a, S.ω.value a b ξ D' = S.ω.value a b ξ D := by
    intro a
    have h1 : S.ω.value a b ξ D = algebraMap S.E K (v a) := by
      rw [← congrFun hD a]
      exact (S.G.evalIdentity_11 S.homogeneous a (D.restrictScalars S.k) homogeneousInProof_2 hinImpl).symm
    rw [valueIdentity_18 S hinImpl homogeneousInProof_2 τ hτ D D' hD' a, h1, AlgEquiv.commutes]
  have hzeroImpl : ∀ m, (D' - D) (ξ m) = 0 := by
    intro m
    refine S.spanning K b ξ hinImpl ((D' - D).restrictScalars S.k) (fun a => ?_) m
    have := hvalImpl a
    simp only [LogForms.value, Derivation.coe_restrictScalars, Derivation.coe_sub, Pi.sub_apply, mul_sub,
      Finset.sum_sub_distrib] at this ⊢
    rw [this, sub_self]
  have hallImpl : ∀ t, (D' - D) t = 0 := by
    intro t
    have ht : t ∈ IntermediateField.adjoin S.E (Set.range ξ) := hgen ▸ IntermediateField.mem_top
    exact FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 (D' - D) (S := Set.range ξ)
      (by rintro _ ⟨m, rfl⟩; exact hzeroImpl m)
      (isAlgebraic_algebraMap (⟨t, ht⟩ : IntermediateField.adjoin S.E (Set.range ξ)))
  have := hallImpl (τ w)
  rw [Derivation.sub_apply, sub_eq_zero, hD'] at this
  exact this.symm

private theorem mvPolynomialIdentity_10 {P : S.G.Point K} {ξ : Fin (S.r + 1) → K} (homogeneousInProof_2 : P.SrcCompatAevalIffTgtData ξ) {b : Fin (S.r + 1)}
    (hb : S.ω.Λ b = ∅) (hValueNeZero_22 : ξ b = 1) {y : Fin (S.r + 1) → S.E}
    (hy : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → aeval y q = 0) :
    ∃ p : S.G.Point S.E, p.SrcCompatAevalIffTgtData y ∧ y b = 1 ∧ p ∈ S.supportMatrix P := by
  have hyb : y b = 1 := by
    have h := hy (X b - 1) (by simp [hValueNeZero_22])
    simpa [sub_eq_zero] using h
  have hρ : ∀ i, aeval y (S.ρ i) = 0 := fun i => by
    have h := hy (map (algebraMap S.k S.E) (S.ρ i))
      (by rw [aeval_map_algebraMap]; exact homogeneousInProof_2.aevalIffEval S.homogeneous i)
    rwa [aeval_map_algebraMap] at h
  obtain ⟨p, hp⟩ := LogForms.Point.existsPoint (ω := S.ω) S.homogeneous hρ ⟨b, hb, by rw [hyb]; exact one_ne_zero⟩
  exact ⟨p, hp, hyb, (LogForms.Point.aevalEqZero_5 homogeneousInProof_2 hp hValueNeZero_22 hyb).2 hy⟩

private theorem mvPolynomialGtAeval_4 {P : S.G.Point K} {ξ : Fin (S.r + 1) → K} (homogeneousInProof_2 : P.SrcCompatAevalIffTgtData ξ) {a : S.G.Point S.E}
    {α : Fin (S.r + 1) → S.E} (ha : a.SrcCompatAevalIffTgtData α)
    (hα : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → aeval α q = 0) (c : S.G.Point S.E) :
    ∃ L : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E,
      (P + S.const K c).SrcCompatAevalIffTgtData (fun m => aeval ξ (L m)) ∧ (a + c).SrcCompatAevalIffTgtData fun m => aeval α (L m) := by
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨φ, hφ⟩ := CharZeroMvPolynomialCondition.aevalXIdentity (E := S.E) ξ α hα
  obtain ⟨J, hJImpl, hc⟩ := S.realEqCell A.val Subtype.val_injective φ
  let subsetAdjoinMemRangeSelf_2 : Fin (S.r + 1) → A := fun l => ⟨ξ l, X l, aeval_X ξ l⟩
  have logInProof_170 : (fun l => φ (subsetAdjoinMemRangeSelf_2 l)) = α := funext hφ
  have hPa : (P, a) ∈ J := (hJImpl P a).2 ⟨subsetAdjoinMemRangeSelf_2, homogeneousInProof_2, by rw [logInProof_170]; exact ha⟩
  have hsum : (P + S.const K c, a + c) ∈ J := by
    have h := J.add_mem hPa (hc c)
    rwa [Prod.mk_add_mk, constEqC_2] at h
  obtain ⟨z, hz1Impl, hz2⟩ := (hJImpl _ _).1 hsum
  choose L hL using fun m => (z m).2
  have hIntermediateFieldMembership : ∀ m, z m = aeval subsetAdjoinMemRangeSelf_2 (L m) := fun m =>
    Subtype.ext (by rw [← hL m]; exact (comp_aeval_apply subsetAdjoinMemRangeSelf_2 A.val (L m)).symm)
  refine ⟨L, ?_, ?_⟩
  · have e : (fun m => aeval ξ (L m)) = fun l => A.val (z l) := funext fun m => hL m
    rw [e]
    exact hz1Impl
  · have e : (fun m => aeval α (L m)) = fun l => φ (z l) := funext fun m => by
      rw [hIntermediateFieldMembership m, comp_aeval_apply, logInProof_170]
    rw [e]
    exact hz2

private theorem existsMvPolynomialAeval_5 {P : S.G.Point K} (hP : S.GeneratesInProof P) (H : AddSubgroup (S.G.Point S.E))
    (hH : S.supportMatrix P = (H : Set (S.G.Point S.E))) (D : Derivation S.E K K) (v : Fin S.ω.g → S.E)
    (hD : S.homogeneousRestrictScalars D P = fun a => algebraMap S.E K (v a)) {b : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K}
    (hinImpl : S.ω.AevalCondition b ξ) (homogeneousInProof_2 : P.SrcCompatAevalIffTgtData ξ) (hgen : IntermediateField.adjoin S.E (Set.range ξ) = ⊤)
    (l : Fin (S.r + 1)) {y : Fin (S.r + 1) → S.E}
    (hy : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → aeval y q = 0) :
    ∃ v', ChartAsIdealCondition ξ y (D (ξ l)) v' := by
  classical
  obtain ⟨p, hp, hyb, hPLeSqrt⟩ := mvPolynomialIdentity_10 S homogeneousInProof_2 hinImpl.1 hinImpl.2.1 hy
  have hK : ∀ w : K, ∃ a d : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ d ≠ 0 ∧ w * aeval ξ d = aeval ξ a := by
    intro w
    have hw : w ∈ IntermediateField.adjoin S.E (Set.range ξ) := hgen ▸ IntermediateField.mem_top
    obtain ⟨a, d, rfl⟩ := (IntermediateField.mem_adjoin_range_iff S.E ξ w).1 hw
    by_cases hd : aeval ξ d = 0
    · exact ⟨0, 1, by simp, by simp [hd]⟩
    · exact ⟨a, d, hd, div_mul_cancel₀ _ hd⟩
  choose sumLeMul uniformPointsSucc hda homogeneousInProof_5 using fun m => hK (D (ξ m))
  obtain ⟨z, hz, hz0Impl⟩ := aevalIdentity_40 (ξ := ξ) (h := ∏ m, uniformPointsSucc m) (by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun m _ => hda m)
  rw [map_prod, Finset.prod_ne_zero_iff] at hz0Impl
  obtain ⟨g, hg, hzb, hMulEqMulNonneg⟩ := mvPolynomialIdentity_10 S homogeneousInProof_2 hinImpl.1 hinImpl.2.1 hz
  have hDz : ∀ m, ∃ v', ChartAsIdealCondition ξ z (D (ξ m)) v' := fun m =>
    ⟨aeval z (sumLeMul m) / aeval z (uniformPointsSucc m), sumLeMul m, uniformPointsSucc m, hz0Impl m (Finset.mem_univ m), homogeneousInProof_5 m,
      div_mul_cancel₀ _ (hz0Impl m (Finset.mem_univ m))⟩
  have hc : p - g ∈ S.addSubgroupPoint P := by
    rw [S.supportMatrixIff]
    intro q hq
    rw [hH] at hq hPLeSqrt hMulEqMulNonneg ⊢
    exact H.add_mem hq (H.sub_mem hPLeSqrt hMulEqMulNonneg)
  obtain ⟨T, hT⟩ := UltrafilterTendstoTendstoCharZero.GeneratesInProof.homogeneousEqConst S hP
  let c : S.addSubgroupPoint P := ⟨p - g, hc⟩
  let τ := T (.ofAdd c)
  let σ := T (.ofAdd (-c))
  have hστ : ∀ w, σ (τ w) = w := by
    intro w
    have h1 : σ * τ = 1 := by rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]
    rw [← AlgEquiv.mul_apply, h1, AlgEquiv.one_apply]
  have hLe_103 : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K (p - g) := hT c
  have hHomogeneousEqConst : S.G.map S.homogeneous ((σ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K (-(p - g)) :=
    hT (-c)
  obtain ⟨L, hL1Impl, hL2⟩ := mvPolynomialGtAeval_4 S homogeneousInProof_2 hg hz (p - g)
  rw [show g + (p - g) = p by abel] at hL2
  obtain ⟨u, hu, hValueNonneg_33⟩ := hp.existsAlgebraMapRange hL2
  have hLbImpl : aeval z (L b) ≠ 0 := by
    have h := congrFun hValueNonneg_33 b
    simp only [Pi.smul_apply, smul_eq_mul, hyb, mul_one] at h
    rw [h]
    exact hu
  have hConstEqBy : (P + S.const K (p - g)).SrcCompatAevalIffTgtData fun m => τ (ξ m) := by
    rw [← hLe_103]
    exact S.G.pointGtHIdentityGt S.homogeneous _ homogeneousInProof_2
  obtain ⟨w, -, hwe⟩ := hL1Impl.existsAlgebraMapRange hConstEqBy
  have hwb : w * aeval ξ (L b) = 1 := by
    have h := congrFun hwe b
    simp only [Pi.smul_apply, smul_eq_mul, hinImpl.2.1, map_one] at h
    exact h.symm
  have inlInProof_60 : τ (ξ l) = aeval ξ (L l) * (aeval ξ (L b))⁻¹ := by
    have h := congrFun hwe l
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [h, eq_inv_of_mul_eq_one_left hwb, mul_comm]
  have hCardIdentity_10 : ∃ v', ChartAsIdealCondition ξ z (τ (D (ξ l))) v' := by
    rw [← hDValueEq S hinImpl homogeneousInProof_2 hgen D v hD τ hLe_103, inlInProof_60, Derivation.leibniz, Derivation.leibniz_inv]
    obtain ⟨v₁, h₁⟩ := existsAeval_2 D hDz (L l)
    obtain ⟨v₂, h₂⟩ := existsAeval_2 D hDz (L b)
    have hi := (aevalInProof_41 ξ z (L b)).fderivIdentity hz hLbImpl
    simp only [smul_eq_mul, pow_two]
    exact ⟨_, ((aevalInProof_41 ξ z (L l)).mul ((hi.mul hi).existsCharZeroIsAlgClosed.mul h₂)).add (hi.mul h₁)⟩
  obtain ⟨M, hM1, hM2⟩ := mvPolynomialGtAeval_4 S homogeneousInProof_2 hp hy (-(p - g))
  rw [show p + -(p - g) = g by abel] at hM2
  obtain ⟨u', hu', boundedDegree_139⟩ := hg.existsAlgebraMapRange hM2
  have hZInProof : ∀ m, aeval y (M m) = u' * z m := fun m => by
    have h := congrFun boundedDegree_139 m
    simpa only [Pi.smul_apply, smul_eq_mul] using h
  have aevalInProof_87 : (P + S.const K (-(p - g))).SrcCompatAevalIffTgtData fun m => σ (ξ m) := by
    rw [← hHomogeneousEqConst]
    exact S.G.pointGtHIdentityGt S.homogeneous _ homogeneousInProof_2
  obtain ⟨w', -, hHomogeneous_29⟩ := hM1.existsAlgebraMapRange aevalInProof_87
  have hAevalIdentity_87 : w' * aeval ξ (M b) = 1 := by
    have h := congrFun hHomogeneous_29 b
    simp only [Pi.smul_apply, smul_eq_mul, hinImpl.2.1, map_one] at h
    exact h.symm
  have hPowEqOne_2 : ∀ m, ChartAsIdealCondition ξ y ((σ : K →ₐ[S.E] K) (ξ m)) (z m) := by
    intro m
    have h := congrFun hHomogeneous_29 m
    simp only [Pi.smul_apply, smul_eq_mul] at h
    have hMb : aeval y (M b) ≠ 0 := by rw [hZInProof, hzb, mul_one]; exact hu'
    have e3Impl : z m = aeval y (M m) * (aeval y (M b))⁻¹ := by
      rw [hZInProof, hZInProof, hzb, mul_one, mul_comm u', mul_inv_cancel_right₀ hu']
    show ChartAsIdealCondition ξ y (σ (ξ m)) (z m)
    rw [h, eq_inv_of_mul_eq_one_left hAevalIdentity_87, mul_comm, e3Impl]
    exact (aevalInProof_41 ξ y (M m)).mul ((aevalInProof_41 ξ y (M b)).fderivIdentity hy hMb)
  obtain ⟨v₀, h₀⟩ := hCardIdentity_10
  obtain ⟨v', h'⟩ := h₀.map hy hz (σ : K →ₐ[S.E] K) hPowEqOne_2
  exact ⟨v', by simpa only [AlgEquiv.coe_algHom, hστ] using h'⟩

theorem adjoinMembership_17 {P : S.G.Point K} (hP : S.GeneratesInProof P) (H : AddSubgroup (S.G.Point S.E))
    (hH : S.supportMatrix P = (H : Set (S.G.Point S.E))) (D : Derivation S.E K K) (v : Fin S.ω.g → S.E)
    (hD : S.homogeneousRestrictScalars D P = fun a => algebraMap S.E K (v a)) {x : Fin (S.r + 1) → K} (hx : P.SrcCompatAevalIffTgtData x)
    {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅) (hxb : x b ≠ 0) (l : Fin (S.r + 1)) :
    D (x l / x b) ∈ Algebra.adjoin S.E (Set.range fun j => x j / x b) := by
  set ξ : Fin (S.r + 1) → K := fun j => x j / x b
  have homogeneousInProof_2 : P.SrcCompatAevalIffTgtData ξ := by
    have h := hx.smul (inv_ne_zero hxb)
    convert h using 1
    funext j
    simp [ξ, div_eq_inv_mul]
  have hValueNeZero_22 : ξ b = 1 := div_self hxb
  have hinImpl : S.ω.AevalCondition b ξ := ⟨hb, hValueNeZero_22, fun i => homogeneousInProof_2.aevalIffEval S.homogeneous i⟩
  have hgen := UltrafilterTendstoTendstoCharZero.GeneratesInProof.intermediateFieldEqTop S hP homogeneousInProof_2 hValueNeZero_22
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact fMemAeval fun y hy => existsMvPolynomialAeval_5 S hP H hH D v hD hinImpl homogeneousInProof_2 hgen l hy

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_8
