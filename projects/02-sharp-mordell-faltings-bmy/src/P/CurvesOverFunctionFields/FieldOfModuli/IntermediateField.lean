import P.CurvesOverFunctionFields.FieldOfModuli.TrdegFrame

noncomputable section

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli.LtAleph0IffFiniteToMatrix'IdTheory

open Arithmetic.FunctionFieldCurves Arithmetic.FunctionFieldCurves.FieldOfModuli Module IntermediateField
open scoped Classical

theorem existsDerivationPlace (hA : IsAlgClosedGenusCondition) (hC : IsAlgClosedDerivationCondition_2) {Ω F Ω' F' : Type} [Field Ω] [Field F] [Algebra Ω F]
    [IrreducibleSubmoduleCondition Ω F] [Field Ω'] [Field F'] [Algebra Ω' F'] [IsAlgClosed Ω'] (ι : Ω →+* Ω')
    (j : F →+* F') (h : AlgebraMapSubmoduleCondition ι j) (d : Derivation ℤ Ω' Ω') (hd : ∀ c, d (ι c) = 0) :
    ∃ a : Derivation ℤ F' F', RedAlgebraMapMapAlgebraMapOnFunData d a ∧ ∀ P : PlaceImpl Ω' F', P.oneLeFinrank 0 (a P.aevalIff_4) := by
  have h0 : RedAlgebraMapMapAlgebraMapOnFunData (0 : Derivation ℤ Ω Ω) (0 : Derivation ℤ F F) := fun c => by simp
  obtain ⟨a, ha, haj⟩ := (hA Ω F Ω' F' ι j h).2.2.2.2.2.2.2 0 0 d h0 (fun c => by simp [hd])
  exact ⟨a, ha, ((hC Ω F Ω' F' ι j h 0 0 d a h0 ha (fun f => by simp [haj])).1).1
    fun P => Or.inl (by simp)⟩

def intermediateFieldInProof_25 {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra ℂ Ω] [Algebra ℂ Ω'] (e : Ω →ₐ[ℂ] Ω')
    (δ : Derivation ℤ Ω' Ω') (hc : ∀ c : ℂ, δ (algebraMap ℂ Ω' c) = 0) :
    IntermediateField ℂ Ω where
  carrier := {μ | δ (e μ) = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul, Derivation.leibniz] at *
    simp [ha, hb]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    simp [ha, hb]
  algebraMap_mem' c := by simp [hc]
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq, map_inv₀, Derivation.leibniz_inv] at *
    simp [ha]

theorem valueEqZero_980 (hD : IntermediateFieldAdjoinCondition_3) {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra ℂ Ω]
    [Algebra ℂ Ω'] (e : Ω →ₐ[ℂ] Ω') {s : Set Ω} (ht : IsTranscendenceBasis ℂ ((↑) : s → Ω))
    (δ : Derivation ℤ Ω' Ω') (hc : ∀ c : ℂ, δ (algebraMap ℂ Ω' c) = 0)
    (hs : ∀ l : s, δ (e l) = 0) (μ : Ω) : δ (e μ) = 0 := by
  have hle : adjoin ℂ (Set.range ((↑) : s → Ω)) ≤ intermediateFieldInProof_25 e δ hc :=
    adjoin_le_iff.mpr (by rintro _ ⟨l, rfl⟩; exact hs l)
  set L := adjoin ℂ (Set.range ((↑) : s → Ω))
  let _ : Algebra L Ω' := (e.toRingHom.comp (algebraMap L Ω)).toAlgebra
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have hμ : IsAlgebraic L μ := ht.isAlgebraic_field.isAlgebraic μ
  let f : Ω →ₐ[L] Ω' := { e.toRingHom with commutes' := fun _ => rfl }
  exact ((hD L Ω').2 (e μ)).mp (hμ.algHom f) δ (fun c => hle c.2)

theorem valueEqZero_1394 {ι κ K K' : Type} [Fintype ι] [Fintype κ] [Field K] [Field K'] (σ : K →+* K')
    (A : Matrix ι κ K) (hA : ∀ c : ι → K, (∀ m, ∑ k, c k * A k m = 0) → c = 0) (c' : ι → K')
    (hc : ∀ m, ∑ k, c' k * σ (A k m) = 0) : c' = 0 := by
  have hinj : LinearMap.ker (Matrix.toLin' A.transpose) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc0
    apply hA c
    intro m
    have := congrFun hc0 m
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  obtain ⟨g, hg⟩ := (Matrix.toLin' A.transpose).exists_leftInverse_of_injective hinj
  have hB : LinearMap.toMatrix' g * A.transpose = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A.transpose, ← LinearMap.toMatrix'_comp, hg,
      LinearMap.toMatrix'_id]
  have hz : (A.transpose.map σ).mulVec c' = 0 := by
    funext m
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hc m
  calc c' = ((LinearMap.toMatrix' g * A.transpose).map σ).mulVec c' := by
        rw [hB, Matrix.map_one _ σ.map_zero σ.map_one, Matrix.one_mulVec]
    _ = 0 := by
        rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]

theorem valueEqZero_1467 (hL : CardInjectiveSupportMonomialPrimes) (hP : FrameDerivationCondition) (hD : IntermediateFieldAdjoinCondition_3) (hE : ArithmeticSubringConditionCondition)
    {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (n : ℕ)
    (htrImpl : Algebra.trdeg ℂ Ω = n) (hflatImpl : ∀ d : Derivation ℤ Ω Ω, ProjectiveVarietiesCondition_3 d → Flat F d → d = 0)
    {Ω' F' : Type} [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω']
    (i e : Ω →ₐ[ℂ] Ω') (j j' : F →+* F') (hi : AlgebraMapSubmoduleCondition i.toRingHom j)
    (he : AlgebraMapSubmoduleCondition e.toRingHom j') (d' : Derivation ℤ Ω' Ω') (hd' : ∀ c, d' (i c) = 0)
    (μ : Ω) : d' (e μ) = 0 := by
  have : CharZero Ω := IrreducibleSubmoduleCondition.charZeroInProof (k := Ω) (F := F)
  obtain ⟨hA, hB, hC, -⟩ := hE
  obtain ⟨x, hx, -⟩ := IrreducibleSubmoduleCondition.heightOneSpectrumEqAsIdeal (k := Ω) (F := F)
  obtain ⟨rangeNatDegree_2, hDx⟩ := hL.frameCondition Ω F x fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  let X : Frame Ω F := ⟨x, rangeNatDegree_2, hDx⟩
  have hA' := hA Ω F Ω' F' e.toRingHom j' he
  have : IrreducibleSubmoduleCondition Ω' F' := hA'.1
  obtain ⟨X', hCoeffIdentityIdentity, -, hToRingHom_3⟩ := hB Ω F Ω' F' e.toRingHom j' he X
  obtain ⟨hlift, θ, hHlift_9, hHlift_10, -⟩ := hP Ω F X
  obtain ⟨-, θ', hCoeFnAddMonoidHomApply_2, hCoeFnAddMonoidHomApply, -⟩ := hP Ω' F' X'
  obtain ⟨s, ht⟩ := exists_isTranscendenceBasis ℂ Ω
  have : Finite s := by
    rw [← Cardinal.lt_aleph0_iff_finite, ht.cardinalMk_eq_trdeg, htrImpl]
    exact Cardinal.natCast_lt_aleph0
  have : Fintype s := Fintype.ofFinite s
  have nonnegativeLeMax : ∀ k : s, ∃ p : Derivation ℤ Ω Ω, (∀ c : ℂ, p (algebraMap ℂ Ω c) = 0) ∧
      ∀ l : s, p l = if l = k then 1 else 0 := fun k => by
    obtain ⟨p, hp0, hp1⟩ := ((hD ℂ Ω).1 s (↑) ht 0 fun l => if l = k then 1 else 0).exists
    exact ⟨p, fun c => by simpa using hp0 c, hp1⟩
  choose p hp0 hp1 using nonnegativeLeMax
  choose a ha using fun k => (hlift (p k) 0).exists
  have redInProof_15 : ∀ k, ∃ p' : Derivation ℤ Ω' Ω', ∀ c, p' (e c) = e (p k c) := fun k => by
    let _ : Algebra Ω Ω' := e.toRingHom.toAlgebra
    obtain ⟨κ, y, hy⟩ := exists_isTranscendenceBasis' Ω Ω'
    obtain ⟨q, hq, -⟩ := ((hD Ω Ω').1 κ y hy ((Algebra.linearMap Ω Ω').compDer (p k)) 0).exists
    exact ⟨q, fun c => hq c⟩
  choose p' hp' using redInProof_15
  choose b hb hbj using fun k => hA'.2.2.2.2.2.2.2 (p k) (a k) (p' k) (ha k).1 (hp' k)
  have mulIdentity_8 : ∀ k, ∀ q ∈ X.R 2 0, flipCondition X' (b k) (j' q) = e (flipCondition X (a k) q) := fun k q hq =>
    (hC Ω F Ω' F' e.toRingHom j' he (p k) (a k) (p' k) (b k) (ha k).1 (hb k) (hbj k)).2 X X'
      hCoeffIdentityIdentity q hq
  have hmem : ∀ q ∈ X.R 2 0, j' q ∈ X'.R 2 0 := fun q hq => by
    rw [hToRingHom_3]; exact Submodule.subset_span ⟨q, hq, rfl⟩
  have hci : ∀ z : ℂ, d' (algebraMap ℂ Ω' z) = 0 := fun z => by
    rw [← i.commutes z]; exact hd' _
  have hcp : ∀ k (z : ℂ), p' k (algebraMap ℂ Ω' z) = 0 := fun k z => by
    rw [← e.commutes z, hp', hp0, map_zero]
  set c : s → Ω' := fun k => d' (e k)
  have hsum : ∀ w, (∑ k, c k • p' k) w = ∑ k, c k * p' k w := fun w => by
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum]
    simp [Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply]
  have hrestImpl : ∀ ν, (d' - ∑ k, c k • p' k) (e ν) = 0 := by
    refine valueEqZero_980 hD e ht _ (fun z => ?_) (fun l => ?_)
    · simp [hsum, hci, hcp]
    · simp only [Derivation.coe_sub, Pi.sub_apply, hsum, hp', hp1]
      simp [c]
  have hOneLeExp : θ' d' = 0 := (hCoeFnAddMonoidHomApply d').mpr (existsDerivationPlace hA hC i.toRingHom j hi d' hd')
  have hIsNonarchimedeanBound : θ' (d' - ∑ k, c k • p' k) = 0 :=
    (hCoeFnAddMonoidHomApply _).mpr (existsDerivationPlace hA hC e.toRingHom j' he _ hrestImpl)
  have hPowEqPowMul_2 : θ' (∑ k, c k • p' k) = 0 := by
    have := congrArg₂ (· - ·) hOneLeExp hIsNonarchimedeanBound
    simpa [map_sub] using this
  have : FiniteDimensional Ω (X.R 2 0) := hL.ratFunc_5 Ω F _
  let mulSumProdUnivTwo := Module.finBasis Ω (X.R 2 0)
  let M : Matrix s (Fin (finrank Ω (X.R 2 0))) Ω := fun k m => θ (p k) (mulSumProdUnivTwo m)
  have hM : ∀ v : s → Ω, (∀ m, ∑ k, v k * M k m = 0) → v = 0 := fun v hvImpl => by
    have hz : θ (∑ k, v k • p k) = 0 := by
      refine mulSumProdUnivTwo.ext fun m => ?_
      simpa [M, map_sum, LinearMap.sum_apply] using hvImpl m
    have hlinImpl : ProjectiveVarietiesCondition_3 (∑ k, v k • p k) := fun z => by
      rw [← Derivation.coeFnAddMonoidHom_apply, map_sum]
      simp [Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply, hp0]
    have h0 := hflatImpl _ hlinImpl ((hHlift_10 _).mp hz)
    funext l
    have := congrArg (fun D : Derivation ℤ Ω Ω => D l) h0
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum] at this
    simpa [Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply, hp1] using this
  have hc0 : c = 0 := by
    refine valueEqZero_1394 e.toRingHom M hM c fun m => ?_
    have := congrArg (fun L : X'.R 2 0 →ₗ[Ω'] Ω' => L ⟨j' (mulSumProdUnivTwo m), hmem _ (mulSumProdUnivTwo m).2⟩) hPowEqPowMul_2
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hCoeFnAddMonoidHomApply_2 _ _ (hb k), mulIdentity_8 k _ (mulSumProdUnivTwo m).2, hHlift_9 _ _ (ha k).1]
    rfl
  exact valueEqZero_980 hD e ht d' hci (fun l => congrFun hc0 l) μ

theorem rangeInclusion_10 (hL : CardInjectiveSupportMonomialPrimes) (hP : FrameDerivationCondition) (hD : IntermediateFieldAdjoinCondition_3) (hE : ArithmeticSubringConditionCondition)
    {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (n : ℕ)
    (htrImpl : Algebra.trdeg ℂ Ω = n) (hflatImpl : ∀ d : Derivation ℤ Ω Ω, ProjectiveVarietiesCondition_3 d → Flat F d → d = 0)
    {Ω' F' : Type} [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω']
    (i e : Ω →ₐ[ℂ] Ω') (j j' : F →+* F') (hi : AlgebraMapSubmoduleCondition i.toRingHom j)
    (he : AlgebraMapSubmoduleCondition e.toRingHom j') : Set.range e ⊆ Set.range i := by
  rintro _ ⟨μ, rfl⟩
  have : CharZero Ω := IrreducibleSubmoduleCondition.charZeroInProof (k := Ω) (F := F)
  have : IsAlgClosed Ω := IrreducibleSubmoduleCondition.isAlgClosedInProof (k := Ω) (F := F)
  let _ : Algebra Ω Ω' := i.toRingHom.toAlgebra
  have halg : IsAlgebraic Ω (e μ) := ((hD Ω Ω').2 (e μ)).mpr fun d hd =>
    valueEqZero_1467 hL hP hD hE n htrImpl hflatImpl i e j j' hi he d hd μ
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one Ω (e μ)
    (IsAlgClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible halg.isIntegral))
  exact ⟨c, hc⟩

end Arithmetic.FunctionFieldCurves.FieldOfModuli.LtAleph0IffFiniteToMatrix'IdTheory

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli

open LtAleph0IffFiniteToMatrix'IdTheory in
theorem hflatSubset : ArithmeticSubringConditionCondition_7 := by
  intro hL hP hD hE _ Ω F _ _ _ _ _ _ htrImpl hflatImpl Ω' F' _ _ _ _ _ i e j j' hi he
  exact Set.Subset.antisymm (rangeInclusion_10 hL hP hD hE _ htrImpl hflatImpl e i j' j he hi)
    (rangeInclusion_10 hL hP hD hE _ htrImpl hflatImpl i e j j' hi he)

end Arithmetic.FunctionFieldCurves.FieldOfModuli
