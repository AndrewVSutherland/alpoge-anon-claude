import P.EffectiveFaltingsCosets.AbelianChartTransfer.AevalIdentity2
import P.EffectiveFaltingsCosets.AbelianChartTransfer.AbelianSettingCondition
import P.EffectiveVojtaInequality.HeightBounds.FramesRoot

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial Corollaries.LogCotangent Arithmetic.V.EffectiveForm

namespace AbelianSettingCondition_9

variable {K : Ground} {A : AbelianVariety K} {r m : ℕ} {c : A.Charts (r + 1)}
  {ρ : Fin m → MvPolynomial (Fin (r + 1)) K} {ω : LogForms ρ} {G₁ : ω.GroupLaw}
  {f : Additive (A.Point (algebraMap K Algebraic)) ≃+ G₁.Point Algebraic}

theorem algOfSize {τ L : Type} [CommRing L] {a a' : ℕ} {y : τ → L} {x : L} (h : a ≤ a')
    (hx : AlgOfSize a y x) : AlgOfSize a' y x := by
  obtain ⟨H, hH, hb, logHeightLeFinrank⟩ := hx
  exact ⟨H, hH, ResizeOfMulInvTheory.boundedDegree h hb, logHeightLeFinrank⟩

theorem preimageInProof_3 (hf : ∀ P x, (f (.ofMul P)).SrcCompatAevalIffTgtData x ↔ c.EtaleCoordinates_2 P x) {a a' : ℕ} (ha : a ≤ a')
    {H : AddSubgroup (G₁.Point Algebraic)} (hH : G₁.PointAlgebraicIndependentCondition a H) :
    c.PointAlgebraicIndependentCondition a' (SubgroupOfCondition_2.preimageImpl f H) := by
  obtain ⟨L, _, _, _, _, δ, o, b, T, hδ, hbo, hind, hsize, hmem⟩ := hH
  refine ⟨L, inferInstance, inferInstance, o, b, T, hbo, hind, fun l => algOfSize ha (hsize l),
    fun P y hy => ?_⟩
  rw [SubgroupOfCondition_2.mem_preimageImpl, hmem]
  have hP := (hf P y).2 hy
  refine forall_congr' fun q => forall_congr' fun e => forall_congr' fun hq => ?_
  rw [ResizeOfMulInvTheory.aevalIff_14 hδ hq, ResizeOfMulInvTheory.aevalIff_14 hP hq]

theorem subringIffEval {κ : Type} {σ : κ → MvPolynomial (Fin (r + 1)) K} (hσ : Homogeneous σ)
    (hf : ∀ P x, (f (.ofMul P)).SrcCompatAevalIffTgtData x ↔ c.EtaleCoordinates_2 P x) {P : A.Point (algebraMap K Algebraic)}
    {x : Fin (r + 1) → Algebraic} (hx : c.EtaleCoordinates_2 P x) : (f (.ofMul P)).subringInProof_3 σ ↔ ∀ i, aeval x (σ i) = 0 :=
  forall_congr' fun i => by
    obtain ⟨e, he⟩ := hσ i
    exact ResizeOfMulInvTheory.aevalIff_14 ((hf P x).2 hx) he

end AbelianSettingCondition_9

open AbelianSettingCondition_9 ResizeOfMulInvTheory in
theorem presentationResize : AbelianSettingCondition_9 := by
  intro aevalAevalInProof presentation abelianSetting G G' hJImpl resize componentsInProof g K _ θ A r c hc κ σ hσ sizedInProof_31 F _ hKLeF P x n z hPx hOneLeAlgebraMap
    hn hz
  obtain ⟨m, ρ, ω, G₁, f, L, _, _, o, ζ, hρ, span, closed, hΛ, hdata, hframesInProof, hgen, hf⟩ :=
    aevalIdentity_60 aevalAevalInProof presentation abelianSetting resize hc
  letI : Algebra K F := (IntermediateField.inclusion hKLeF).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F Algebraic := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  have hdiscInProof_2 : (f (.ofMul P)).subringInProof_3 σ := (subringIffEval hσ hf hPx).2 hOneLeAlgebraMap
  have hnPImpl : (n • f (.ofMul P)).SrcCompatAevalIffTgtData fun l => algebraMap F Algebraic (z l) := by
    rw [← map_nsmul, ← ofMul_pow]
    exact (hf _ _).2 hz
  obtain ⟨H, Q, F'', _, y, hsize, hQ, hPQ, hcos, hdegImpl, hFinrankIdentity⟩ :=
    componentsInProof (G g) K θ r (Fin m) κ ρ hρ ω G₁ span closed hΛ hdata (boundedDegree_51 (addBound_9 hJImpl g) hframesInProof) L o ζ
      hgen σ hσ (fun i => sizedInProof (addBound_9 hJImpl g) (sizedInProof_31 i)) F Algebraic (f (.ofMul P)) n z hdiscInProof_2 hn hnPImpl
  have hrank : finrank ℚ F * finrank F F'' = finrank ℚ (F''.restrictScalars ℚ) := Module.finrank_mul_finrank ℚ F F''
  refine ⟨SubgroupOfCondition_2.preimageImpl f H, (f.symm Q).toMul, F''.restrictScalars ℚ, ‹NumberField F''›, y,
    preimageInProof_3 hf (addBound_111 hJImpl g _) hsize, fun t ht => F''.algebraMap_mem ⟨t, ht⟩,
    (hf _ _).1 (by rw [ofMul_toMul, AddEquiv.apply_symm_apply]; exact hQ), ?_, fun b hb w hw => ?_, ?_, ?_⟩
  · rw [SubgroupOfCondition_2.mem_preimageImpl, ofMul_mul, ofMul_inv, map_add, map_neg, ofMul_toMul, AddEquiv.apply_symm_apply,
      neg_add_eq_sub]
    exact hPQ
  · have h1 := hcos _ ((SubgroupOfCondition_2.mem_preimageImpl f H b).1 hb)
    rw [← AddEquiv.apply_symm_apply f Q, ← map_add, ← ofMul_toMul (f.symm Q), ← ofMul_mul] at h1
    exact (subringIffEval hσ hf hw).1 h1
  · rw [← hrank]
    exact (Nat.mul_le_mul_left _ hdegImpl).trans (addBound_362 hJImpl g _)
  · refine hFinrankIdentity.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast addBound_111 hJImpl g _) ?_)
    linarith [Arithmetic.V.valuationInProof.logNonneg F]

end AbelianSetting
