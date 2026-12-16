module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.GoodReduction.FiniteDimensionalOfRestrictScalars2
public import P.FaltingsHeightBounds.GoodReduction.HuHcardIdentity
public import P.FaltingsHeightBounds.GoodReduction.HindepHspan2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open NumberField IsDedekindDomain Module Neron
open scoped NNReal ENNReal

namespace TopFormModelCoeffCondition_3

theorem iffMapInvInvLeOne {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (u : Valuation K Γ)
    {x : K} (hx : x ≠ 0) : u x < 1 ↔ ¬ u x⁻¹ ≤ 1 := by
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff u).2 hx)), not_le]

theorem valuationIff_40 {s : FieldPointAbsoluteValueStrictData} {L : Type} [Field L] [NumberField L] {a : L →+* AlgebraicClosureCarrier}
    {w : HeightOneSpectrum (𝓞 L)} (hw : s.HermiteCondition a w) (c : L) : s.v (a c) < 1 ↔ w.valuation L c < 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [iffMapInvInvLeOne _ ((map_ne_zero a).2 hc), iffMapInvInvLeOne _ hc, ← map_inv₀, hw]

theorem isAbovePlace {s : FieldPointAbsoluteValueStrictData} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] {a : L →+* AlgebraicClosureCarrier} {a' : L' →+* AlgebraicClosureCarrier} (hb : a'.comp (algebraMap L L') = a)
    {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')} (hw : s.HermiteCondition a w) (hw' : s.HermiteCondition a' w') :
    IsAbovePlace w w' := fun c => by
  rw [← valuationIff_40 hw', ← valuationIff_40 hw, ← RingHom.comp_apply, hb]

theorem powStrictBound_66 {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F] {g n : ℕ} {s : FieldPointAbsoluteValueStrictData} {φ : F} {x : Fin g → F}
    {r : ℝ≥0} (hn : 0 < n) (h : 1 < (r : ℝ≥0∞) * valuationInProof_3 s φ x ^ n) :
    ∃ (v : Valuation F ℝ≥0) (t : ℝ≥0), ArithmeticConditionCondition s v (natDegreeIdentity AlgebraicClosureCarrier φ x) t ∧ 1 < r * t ^ n := by
  unfold valuationInProof_3 at h
  simp only [ENNReal.iSup_pow_of_ne_zero hn.ne', ENNReal.mul_iSup, lt_iSup_iff] at h
  obtain ⟨v, t, hvt, h⟩ := h
  exact ⟨v, t, hvt, by exact_mod_cast h⟩

theorem kaehlerDifferentialIdentity_14 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K} {T : Fin g → K} (hc : CommGroupTopologicalSpaceOpenData w O T) (f : K) :
    ∃ a : Fin g → K, KaehlerDifferential.D L K f = ∑ i, a i • KaehlerDifferential.D L K (T i) := by
  rcases hc.smooth.1 f with hf | hf
  · obtain ⟨a, -, ha⟩ := hc.span f hf
    exact ⟨a, ha⟩
  rcases eq_or_ne f 0 with rfl | h0
  · exact ⟨0, by simp⟩
  obtain ⟨a, -, ha⟩ := hc.span f⁻¹ hf
  refine ⟨fun i => -(f ^ 2) * a i, ?_⟩
  have h1 := (KaehlerDifferential.D L K).leibniz f f⁻¹
  rw [mul_inv_cancel₀ h0, Derivation.map_one_eq_zero] at h1
  have h2 : f • (f • KaehlerDifferential.D L K f⁻¹ + f⁻¹ • KaehlerDifferential.D L K f) = 0 := by
    rw [← h1, smul_zero]
  rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ h0, one_smul] at h2
  have key : KaehlerDifferential.D L K f = -(f ^ 2) • KaehlerDifferential.D L K f⁻¹ := by
    rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm, sq]
    exact h2
  rw [key, ha, Finset.smul_sum]
  simp only [smul_smul]

theorem derivationEqAlgebraMap (hB : CharZeroMatrixCondition) {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K} {T : Fin g → K} (hc : CommGroupTopologicalSpaceOpenData w O T) (φ : K)
    (x : Fin g → K) : ∃ e, natDegreeIdentity L φ x = natDegreeIdentity L e T := by
  choose A hA using fun i => kaehlerDifferentialIdentity_14 hc (x i)
  exact ⟨φ * (Matrix.of A).det, (hB L K g T).1 φ x (Matrix.of A) fun i => by simpa using hA i⟩

theorem eIdentity_8 (hB : CharZeroMatrixCondition) {L F : Type} [Field L] [Field F] [Algebra L F] [CharZero L] {g : ℕ}
    {T : Fin g → F} (hT : AlgebraicIndependent L T) {e e' : F} (h : natDegreeIdentity L e T = natDegreeIdentity L e' T) : e = e' := by
  have h0 := ((hB L F g T).2.1).1 hT
  have h1 : (e - e') • natDegreeIdentity L 1 T = 0 := by
    unfold natDegreeIdentity at h ⊢
    rw [one_smul, sub_smul, h, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right h0)

theorem algebraMapIdentity_11 (hM : CharZeroAlgebraMapCondition) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L'] [Field F']
    [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F')
    (hψ : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a) {g : ℕ} {φ e : F} {x T : Fin g → F}
    (h : natDegreeIdentity L φ x = natDegreeIdentity L e T) : natDegreeIdentity L' (ψ φ) (ψ ∘ x) = natDegreeIdentity L' (ψ e) (ψ ∘ T) := by
  have h1 := (hM L F L' F' a ψ g 2 ![φ, -e] ![x, T] hψ).1 (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [h]
    unfold natDegreeIdentity
    rw [neg_smul, add_neg_cancel])
  rw [Fin.sum_univ_two] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg] at h1
  unfold natDegreeIdentity at h1 ⊢
  rw [neg_smul, add_neg_eq_zero] at h1
  exact h1

theorem univMembership {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} (O : Subalgebra (𝓞 L) K)
    (M : Matrix (Fin g) (Fin g) K) (hM : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  let M' : Matrix (Fin g) (Fin g) O := fun i j => ⟨M i j, hM i j⟩
  have hM' : M = (algebraMap O K).mapMatrix M' := by
    ext i j
    rfl
  rw [hM', ← RingHom.map_det]
  exact (M'.det).2

theorem eMemO (hB : CharZeroMatrixCondition) {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    {g : ℕ} {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K} {T : Fin g → K} (hc : CommGroupTopologicalSpaceOpenData w O T) {e : K}
    (h : RegularOn L (O : Set K) (natDegreeIdentity L e T)) : e ∈ O := by
  obtain ⟨N, a, f, hmem, hω⟩ := h
  choose B hBmem hB' using fun j i => hc.span (f j i) ((hmem j).2 i)
  have hj : ∀ j, natDegreeIdentity L (a j) (f j) = natDegreeIdentity L (a j * (Matrix.of (B j)).det) T := fun j =>
    (hB L K g T).1 (a j) (f j) (Matrix.of (B j)) fun i => by simpa using hB' j i
  have hsum : natDegreeIdentity L e T = natDegreeIdentity L (∑ j, a j * (Matrix.of (B j)).det) T := by
    rw [hω]
    refine (Finset.sum_congr rfl fun j _ => hj j).trans ?_
    unfold natDegreeIdentity
    rw [Finset.sum_smul]
  rw [eIdentity_8 hB hc.indep hsum]
  exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (hmem j).1
    (univMembership O _ fun i k => by simpa using hBmem j i k)

end TopFormModelCoeffCondition_3

open TopFormModelCoeffCondition_3 NumberFieldMvPolynomialCondition_4.NumberFieldMvPolynomialCondition_10 in
public theorem hcompHchart : ArithmeticAbelianHeightsCondition_348 := by
  intro hB hM hC hD L K F _ _ _ _ _ _ a ψ hclImpl g m s w n d hMulMemAdjoin hlt hn
  obtain ⟨v, t, hvt, h1⟩ := powStrictBound_66 hn hlt
  obtain ⟨T, hMap_301, hch, hKInProof_5, hKInProof_6⟩ := ((hC F s v g).2 _ t hvt).1
  obtain ⟨L₂, K₂, _, _, _, _, _, b, a', ψ₂, w₂, O, T₂, _, hcomp, hab, hIsClosedEqIsClosedOfMemIrreducible_2, hψ₂, hHcompHchart, hchart, hT, -, hO⟩ :=
    hD L K F a ψ hclImpl g s v T hMap_301 hch
  letI : Algebra L L₂ := b.toAlgebra
  have hw₂ : IsAbovePlace w w₂ := isAbovePlace hab hMulMemAdjoin hHcompHchart
  obtain ⟨e, he⟩ := derivationEqAlgebraMap hB hchart (algebraMap K K₂ (m.coeff : K))
    fun j => algebraMap K K₂ (m.coord j : K)
  have heF : ψ₂ e = hMap_301 := by
    have h := algebraMapIdentity_11 hM a' ψ₂ hIsClosedEqIsClosedOfMemIrreducible_2.1 he
    have hx : ψ₂ ∘ (fun j => algebraMap K K₂ (m.coord j : K)) = fun j => ψ (m.coord j : K) := by
      funext j
      exact RingHom.congr_fun hψ₂ _
    rw [hx, hT, show ψ₂ (algebraMap K K₂ (m.coeff : K)) = ψ m.coeff from RingHom.congr_fun hψ₂ _, hKInProof_5] at h
    exact (eIdentity_8 hB hch.frame.basis.1 h).symm
  have hb : ∀ z : L₂, ψ₂ (algebraMap L₂ K₂ z) = algebraMap AlgebraicClosureCarrier F (a' z) := fun z =>
    RingHom.congr_fun hIsClosedEqIsClosedOfMemIrreducible_2.1 z
  have sumBound : a' (b d) = a d := RingHom.congr_fun hab d
  have hvy : 1 < v (ψ₂ (algebraMap L₂ K₂ (b d) * e ^ n)) := by
    simp only [map_mul, map_pow, hb, hch.place.const, heF, hKInProof_6, sumBound]
    exact h1
  have hy0 : algebraMap L₂ K₂ (b d) * e ^ n ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero] at hvy
    exact absurd hvy (not_lt.2 zero_le_one)
  have hyO : (algebraMap L₂ K₂ (b d) * e ^ n)⁻¹ ∈ O := by
    rw [hO, map_inv₀, map_inv₀]
    exact inv_le_one_of_one_le₀ hvy.le
  obtain ⟨L₁, _, _, a₁, hL₁⟩ := finiteDimensionalOfRestrictScalars L L₂ w w₂ hw₂
  refine ⟨L₁, inferInstance, inferInstance, a₁, ?_⟩
  intro L'' K'' _ _ _ _ _ b' lKInProof_3 j hj w'' c hc isAbovePlace_4
  have hjb : j = b'.comp a₁ := RingHom.ext fun z =>
    (algebraMap L'' K'').injective (RingHom.congr_fun (hj.trans lKInProof_3.1) z)
  subst hjb
  obtain ⟨β, hβ, hLogBound_62⟩ := hL₁ L'' b' w'' isAbovePlace_4
  haveI : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
  obtain ⟨κ, hκ, hContentIdentity⟩ := NumberFieldTopFormModelCondition.huHcardIdentity_3 β (algebraMap L'' K'') (algebraMap K K'') hcomp
    (by rw [hβ]; exact lKInProof_3)
    (by letI := β.toAlgebra; exact Module.Finite.of_restrictScalars_finite ℚ L₂ L'')
  letI : Algebra L₂ L'' := β.toAlgebra
  letI : Algebra K₂ K'' := κ.toAlgebra
  obtain ⟨valuationSubringK, hHindepHspanHchart, hHindepHspanHchart_2⟩ := hindepHspan L₂ K₂ g w₂ O T₂ hchart L'' K'' w'' hContentIdentity hLogBound_62
  have hLIdentity : m.algebraMapCoeff L'' K'' = natDegreeIdentity L'' (κ e) (algebraMap K₂ K'' ∘ T₂) := by
    have h := algebraMapIdentity_11 hM β κ hContentIdentity.1 he
    have hx : κ ∘ (fun j => algebraMap K K₂ (m.coord j : K)) = fun j => algebraMap K K'' (m.coord j : K) := by
      funext j
      exact RingHom.congr_fun hκ _
    rw [hx, show κ (algebraMap K K₂ (m.coeff : K)) = algebraMap K K'' (m.coeff : K) from
      RingHom.congr_fun hκ _] at h
    exact h
  have hreg : RegularOn L'' (valuationSubringK : Set K'')
      (natDegreeIdentity L'' (algebraMap L'' K'' c * κ e) (algebraMap K₂ K'' ∘ T₂)) := by
    have h := hc valuationSubringK hHindepHspanHchart.smooth fun r => (hHindepHspanHchart.above _).2 (w''.valuation_le_one (K := L'') r)
    rw [hLIdentity] at h
    unfold natDegreeIdentity at h ⊢
    rwa [smul_smul] at h
  have hce : algebraMap L'' K'' c * κ e ∈ valuationSubringK := eMemO hB hHindepHspanHchart hreg
  have hAlgebraMapIdentity_221 : κ (algebraMap L₂ K₂ (b d) * e ^ n)⁻¹ ∈ valuationSubringK := hHindepHspanHchart_2 _ hyO
  have hAlgebraMapIdentity_47 : κ (algebraMap L₂ K₂ (b d)) = algebraMap L'' K'' ((b'.comp a₁) d) := by
    rw [← RingHom.congr_fun hβ d]
    exact RingHom.congr_fun hContentIdentity.1 (b d)
  have hAlgebraMapNeMapNeZero_6 : κ (algebraMap L₂ K₂ (b d) * e ^ n) ≠ 0 := (map_ne_zero κ).2 hy0
  rw [map_mul, map_pow, hAlgebraMapIdentity_47] at hAlgebraMapNeMapNeZero_6
  have hd0Impl : (b'.comp a₁) d ≠ 0 := fun h0 => hAlgebraMapNeMapNeZero_6 (by rw [h0, map_zero, zero_mul])
  have he0 : κ e ≠ 0 := fun h0 => hAlgebraMapNeMapNeZero_6 (by rw [h0, zero_pow hn.ne', mul_zero])
  have hmem : algebraMap L'' K'' (c ^ n / (b'.comp a₁) d) ∈ valuationSubringK := by
    have h := valuationSubringK.mul_mem (valuationSubringK.pow_mem hce n) hAlgebraMapIdentity_221
    rw [map_inv₀, map_mul, map_pow, hAlgebraMapIdentity_47] at h
    convert h using 1
    rw [map_div₀, map_pow, mul_pow, mul_inv, div_eq_mul_inv, mul_mul_mul_comm,
      mul_inv_cancel₀ (pow_ne_zero n he0), mul_one]
  rw [hHindepHspanHchart.above, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hd0Impl))] at hmem
  exact hmem

end Arithmetic.AbelianHeights.Dual
