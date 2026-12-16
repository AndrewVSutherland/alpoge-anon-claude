module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.AevalIffFilter
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.AlgebraMapMemPow
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.JNePow
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.LamIdentity
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.MatrixNatDegree

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_2
open MvPolynomial

section
variable (S : UltrafilterTendstoTendstoCharZero) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

def conj (s : L ≃+* L) (σ : S.E ≃+* S.E) (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a))
    (D : Derivation S.E L L) : Derivation S.E L L where
  toFun x := s (D (s.symm x))
  map_add' x y := by simp
  map_smul' c x := by
    have hc : s.symm (algebraMap S.E L c) = algebraMap S.E L (σ.symm c) := by
      apply s.injective
      rw [hs, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    simp only [Algebra.smul_def, map_mul, hc, RingHom.id_apply]
    rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def, map_mul, hs, RingEquiv.apply_symm_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
      RingEquiv.apply_symm_apply]

theorem conjIdentity_3 (s : L ≃+* L) (σ : S.E ≃+* S.E) (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a))
    (D : Derivation S.E L L) (x : L) : conj S s σ hs D x = s (D (s.symm x)) := rfl

theorem surjectiveConj (s : L ≃+* L) (σ : S.E ≃+* S.E) (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a)) :
    Function.Surjective (conj S s σ hs) := by
  have hs' : ∀ a, s.symm (algebraMap S.E L a) = algebraMap S.E L (σ.symm a) := fun a => by
    apply s.injective
    rw [hs, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  intro D
  refine ⟨conj S s.symm σ.symm hs' D, ?_⟩
  ext x
  simp [conjIdentity_3]

theorem aevalIdentity_111 (D : Derivation S.E L L) (P : S.G.Point L) (a : Fin S.ω.g) :
    S.homogeneousRestrictScalars D P a = ∑ l, aeval (P.arithmeticAbelianHeights_46 S.homogeneous) (S.ω.c a (P.chartImpl S.homogeneous) l) *
      D (P.arithmeticAbelianHeights_46 S.homogeneous l) := by
  simp only [UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars]
  rw [S.G.evalIdentity_11 S.homogeneous a _ (P.chartInProof_2 S.homogeneous).2 (P.chartInProof_2 S.homogeneous).1]
  rfl

theorem addIdentity_102 (D D' : Derivation S.E L L) (P : S.G.Point L) :
    S.homogeneousRestrictScalars (D + D') P = S.homogeneousRestrictScalars D P + S.homogeneousRestrictScalars D' P := by
  funext a
  simp only [aevalIdentity_111, Pi.add_apply, Derivation.coe_add, mul_add, Finset.sum_add_distrib]

theorem mulIdentity_352 (c : L) (D : Derivation S.E L L) (P : S.G.Point L) :
    S.homogeneousRestrictScalars (c • D) P = c • S.homogeneousRestrictScalars D P := by
  funext a
  simp only [aevalIdentity_111, Pi.smul_apply, Derivation.coe_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

def derivationInProof_40 (P : S.G.Point L) : Derivation S.E L L →ₗ[L] (Fin S.ω.g → L) where
  toFun D := S.homogeneousRestrictScalars D P
  map_add' D D' := addIdentity_102 S D D' P
  map_smul' c D := mulIdentity_352 S c D P

theorem conjIdentity_4 (s : L ≃ₐ[S.k] L) (σ : S.E ≃+* S.E)
    (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a)) (D : Derivation S.E L L) (Q : S.G.Point L)
    (a : Fin S.ω.g) :
    S.homogeneousRestrictScalars (conj S s.toRingEquiv σ hs D) (S.G.map S.homogeneous (s : L →ₐ[S.k] L) Q) a =
      s (S.homogeneousRestrictScalars D Q a) := by
  simp only [UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars]
  exact S.G.algebraMapIdentity_11 S.homogeneous (s : L →ₐ[S.k] L) a _ _ (fun t => by
    simp [conjIdentity_3]) Q

end

theorem powIdentity_324 {E : Type} [Field E] (σ : E ≃+* E) (j : ℕ) (a : E) : (σ ^ j) a = σ^[j] a := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih => rw [pow_succ, Function.iterate_succ_apply, ← ih]; rfl

theorem arithmeticActionIff_10 (S : UltrafilterTendstoTendstoCharZero) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] (P : S.G.Point K) (Γ : Subgroup (S.E ≃ₐ[S.k] S.E))
    (hΓ : ∀ τ ∈ Γ, ∀ p, p ∈ S.supportMatrix P ↔ S.arithmeticActionImpl τ p ∈ S.supportMatrix P) {σ : S.E ≃ₐ[S.k] S.E} (hσ : σ ∈ Γ)
    (b : S.G.Point S.E) : b ∈ S.addSubgroupPoint P ↔ S.arithmeticActionImpl σ b ∈ S.addSubgroupPoint P := by
  have hinv : ∀ τ ∈ Γ, ∀ b, b ∈ S.addSubgroupPoint P → S.arithmeticActionImpl τ b ∈ S.addSubgroupPoint P := by
    intro τ hτ b hb
    rw [S.supportMatrixIff] at hb ⊢
    intro p hp
    have h1 : S.arithmeticActionImpl τ (S.arithmeticActionImpl τ⁻¹ p) = p := by
      rw [← Module.End.mul_apply, ← S.arithmeticActionIdentity, mul_inv_cancel, S.arithmeticActionEqEval, Module.End.one_apply]
    have h2 := hb _ ((hΓ τ⁻¹ (inv_mem hτ) p).1 hp)
    rw [← h1, ← map_add]
    exact (hΓ τ hτ _).1 h2
  refine ⟨hinv σ hσ b, fun h => ?_⟩
  have := hinv σ⁻¹ (inv_mem hσ) _ h
  rwa [← Module.End.mul_apply, ← S.arithmeticActionIdentity, inv_mul_cancel, S.arithmeticActionEqEval, Module.End.one_apply] at this

theorem haveIIsAlgebraic : CorollariesLogCotangentCondition_2 := by
  intro ihxInProof_2 hSub tInProof_3 dualNumber_36 hGermIdentity_2 hdescInProof_3 S K _ _ _ _ P hP
  classical
  haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  obtain ⟨F₀, hF₀, hEInclusion, -⟩ := ihxInProof_2 S K P
  obtain ⟨m, p, e, lam, -, hN, hlam⟩ := S.lamIffSubmodule P
  set C : Set S.E := Set.range fun boundedDegreePolynomial : Fin p × Fin S.ω.g => lam boundedDegreePolynomial.1 boundedDegreePolynomial.2 with hC
  haveI : Finite C := Set.finite_range _ |>.to_subtype
  haveI : FiniteDimensional S.k (IntermediateField.adjoin S.k C) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨F₀ ⊔ IntermediateField.adjoin S.k C, inferInstance, ?_⟩
  intro σ hσ Φ hΦ A hA hAbsNormIdentity
  have hIntermediateFieldIdentity_2 : ∀ x ∈ F₀ ⊔ IntermediateField.adjoin S.k C, σ x = x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ
  have algebraMapInProof_146 : σ ∈ F₀.fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => hIntermediateFieldIdentity_2 x (le_sup_left (a := F₀) hx)
  have hLamIdentity_69 : ∀ b a, σ (lam b a) = lam b a := fun b a =>
    hIntermediateFieldIdentity_2 _ (le_sup_right (a := F₀) (IntermediateField.subset_adjoin S.k C ⟨(b, a), rfl⟩))
  have hstab := arithmeticActionIff_10 S P _ hEInclusion algebraMapInProof_146
  obtain ⟨Ψ, hn, h0, hΨ⟩ := monicEqZero (S.arithmeticActionImpl σ) (S.addSubgroupPoint P) hstab hΦ
  obtain ⟨𝒰, hPointMembership, hPointMembership_2⟩ := pointMembership S P hA.2
  obtain ⟨L, _, _, _, _, g, γ, hgs, hg, hγ, hloc, sizedInProof_31⟩ := hGermIdentity_2 S (S.G.Point S.E) 𝒰
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap S.E L).injective
  obtain ⟨s, hsg, hSumEqBy_4⟩ := sizedInProof_31 σ
  have insertInProof_7 : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a) := by
    intro a
    have := hsg (algebraMap S.E _ a)
    rw [AlgHom.commutes] at this
    have h2 : (fun i => σ ((algebraMap S.E (S.G.Point S.E → S.E)) a i)) = algebraMap S.E _ (σ a) := by
      funext i
      simp
    rw [this, h2, AlgHom.commutes]
  have hz := fun t {q} {e} (hq : MvPolynomial.IsHomogeneous q e) => aevalIffFilter S 𝒰 g hg γ hγ t hq
  set ξ := γ id with hξ
  have homogeneousInProof_2 : P.Specialises S.E ξ := by
    intro q e hq h0
    rw [hz id hq]
    filter_upwards [hPointMembership] with t ht
    exact hA.1 ht q e hq h0
  have hSpecialisesEqBy_2 : ξ.Specialises S.E P := by
    intro q e hq h0
    by_contra hNeInProof
    rw [hz id hq] at h0
    obtain ⟨t, h1, h2⟩ := (h0.and (hPointMembership_2 q e hq hNeInProof)).exists
    exact h2 h1
  have hdenseImpl : ∀ B ∈ 𝒰, S.MvPolynomialIsHomogeneousCondition_8 (A ∩ B) P := by
    intro B hB q e hq h0
    refine hSpecialisesEqBy_2 q e hq ((hz id hq).2 ?_)
    filter_upwards [Filter.inter_mem hPointMembership hB] with t ht
    exact h0 t ht
  have hclImpl : ∀ (u : S.G.Point S.E → S.G.Point S.E) (X : Set (S.G.Point S.E)), (∀ᶠ t in (𝒰 : Filter _), u t ∈ X) →
      S.MvPolynomialIsHomogeneousCondition_8 X (γ u) := by
    intro u X hu q e hq h0
    rw [hz u hq]
    filter_upwards [hu] with t ht using h0 _ ht
  obtain ⟨f, hFromSpecIdentity⟩ := UltrafilterTendstoTendstoCharZero.GeneratesInProof.subsetAdjoinIdentity S hP homogeneousInProof_2 hSpecialisesEqBy_2
  let pointArithmeticAction : ℕ → S.G.Point L := fun i => γ fun t => (S.arithmeticActionImpl σ ^ i) t
  have hValueNonneg_21 : pointArithmeticAction 0 = ξ := by
    simp only [pointArithmeticAction, pow_zero, Module.End.one_apply]
    rfl
  have hSupportMembership_2 : ∀ i, S.G.map S.homogeneous (s : L →ₐ[S.k] L) (pointArithmeticAction i) = pointArithmeticAction (i + 1) := by
    intro i
    simp only [pointArithmeticAction]
    rw [hSumEqBy_4]
    congr 1
    funext t
    rw [pow_succ', Module.End.mul_apply]
  have hkill : ∀ b (v : Fin S.ω.g → S.E), (∃ D, S.homogeneousRestrictScalars D P = fun a => algebraMap S.E K (v a)) →
      ∑ a, lam b a * v a = 0 := by
    intro b v hvImpl
    have h1 := (hN v).1 hvImpl
    have := (hlam S.E v).2 (by simpa using h1) b
    simpa [smul_eq_mul] using this
  have hrel : ∀ (D : Derivation S.E L L) b, ∑ i ∈ Finset.range (Ψ.natDegree + 1),
      (Ψ.coeff i : L) * ∑ a, lam b a • S.homogeneousRestrictScalars D (pointArithmeticAction i) a = 0 := by
    intro D b
    have hcl' : S.MvPolynomialIsHomogeneousCondition_8 (S.addSubgroupPoint P : Set _) (γ fun t => Polynomial.aeval (S.arithmeticActionImpl σ) Ψ t) :=
      hclImpl _ _ (by filter_upwards [hPointMembership] with t ht using hΨ t (hAbsNormIdentity t ht))
    have halImpl := tInProof_3 S K L P _ hP hcl' (lam b) (hkill b) D
    have hsum : (γ fun t => Polynomial.aeval (S.arithmeticActionImpl σ) Ψ t) =
        ∑ i ∈ Finset.range (Ψ.natDegree + 1), Ψ.coeff i • pointArithmeticAction i := by
      have : (fun t => Polynomial.aeval (S.arithmeticActionImpl σ) Ψ t) =
          ∑ i ∈ Finset.range (Ψ.natDegree + 1), Ψ.coeff i • fun t => (S.arithmeticActionImpl σ ^ i) t := by
        funext t
        simp [Polynomial.aeval_eq_sum_range, Finset.sum_apply, LinearMap.sum_apply]
      rw [this, map_sum]
      simp only [map_zsmul, pointArithmeticAction]
    rw [hsum] at halImpl
    have hvImpl : ∀ a, S.homogeneousRestrictScalars D (∑ i ∈ Finset.range (Ψ.natDegree + 1), Ψ.coeff i • pointArithmeticAction i) a =
        ∑ i ∈ Finset.range (Ψ.natDegree + 1), (Ψ.coeff i : L) * S.homogeneousRestrictScalars D (pointArithmeticAction i) a := by
      intro a
      simp only [UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars, map_sum, map_zsmul, zsmul_eq_mul]
    simp only [hvImpl, Finset.smul_sum, Finset.mul_sum] at halImpl ⊢
    rw [Finset.sum_comm] at halImpl
    rw [← halImpl]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [Algebra.smul_def]
    ring
  let W : Derivation S.E L L →ₗ[L] (Fin Ψ.natDegree × Fin p → L) :=
    { toFun := fun D ib => ∑ a, lam ib.2 a • S.homogeneousRestrictScalars D (pointArithmeticAction ib.1) a
      map_add' := fun D D' => by
        funext ib
        simp only [addIdentity_102, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c D => by
        funext ib
        simp only [mulIdentity_352, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun a _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring }
  set matrixInProof_54 : L ≃+* L := s.toRingEquiv with hSMemR
  set σR : S.E ≃+* S.E := σ.toRingEquiv with hMatrixZModEqMapSub
  have hMatrixEqAlgebraMap_2 : ∀ a, matrixInProof_54 (algebraMap S.E L a) = algebraMap S.E L (σR a) := insertInProof_7
  have hLamIdentity_28 : ∀ b a (x : L), s (lam b a • x) = lam b a • s x := by
    intro b a x
    rw [Algebra.smul_def, map_mul, insertInProof_7, hLamIdentity_69, ← Algebra.smul_def]
  have hvs : ∀ D i a, s (S.homogeneousRestrictScalars D (pointArithmeticAction i) a) = S.homogeneousRestrictScalars (conj S matrixInProof_54 σR hMatrixEqAlgebraMap_2 D) (pointArithmeticAction (i + 1)) a := by
    intro D i a
    rw [← hSupportMembership_2, conjIdentity_4 S s σR insertInProof_7]
  have hstepImpl : ∀ D, (fun ib => s (W D ib)) =
      ((matrixNatDegree Ψ p).map (algebraMap ℚ L)).mulVec (W (conj S matrixInProof_54 σR hMatrixEqAlgebraMap_2 D)) := by
    intro D
    funext ib
    rw [algebraMapEqNatDegree_2]
    simp only [W, LinearMap.coe_mk, AddHom.coe_mk, map_sum, hLamIdentity_28, hvs]
    split_ifs with h
    · rfl
    · have hi : (ib.1 : ℕ) + 1 = Ψ.natDegree := by omega
      have hr := hrel (conj S matrixInProof_54 σR hMatrixEqAlgebraMap_2 D) ib.2
      rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range (fun i => (Ψ.coeff i : L) *
        ∑ a, lam ib.2 a • S.homogeneousRestrictScalars (conj S matrixInProof_54 σR hMatrixEqAlgebraMap_2 D) (pointArithmeticAction i) a), Polynomial.coeff_natDegree] at hr
      have hlead : (Ψ.leadingCoeff : L) ≠ 0 := by
        have : Ψ ≠ 0 := by
          rintro rfl
          simp at hn
        exact_mod_cast Polynomial.leadingCoeff_ne_zero.2 this
      rw [hi, eq_div_iff hlead]
      linear_combination hr
  have hT : ∀ v ∈ LinearMap.range W, ∃ u ∈ LinearMap.range W,
      (fun i => matrixInProof_54 (v i)) = ((matrixNatDegree Ψ p).map (algebraMap ℚ L)).mulVec u := by
    rintro v ⟨D, rfl⟩
    exact ⟨W (conj S matrixInProof_54 σR hMatrixEqAlgebraMap_2 D), ⟨_, rfl⟩, hstepImpl D⟩
  have hToRingEquivDistinct : ∀ a, ∃ j : ℕ, j ≠ 0 ∧ σR^[j] a = a := fun a => jNePow σ a
  have hE := hdescInProof_3 S.E σR (fun a => by
    obtain ⟨j, hj, h⟩ := hToRingEquivDistinct a
    exact ⟨j, hj, by rw [powIdentity_324]; exact h⟩) (Fin Ψ.natDegree × Fin p) (matrixNatDegree Ψ p)
    (isUnitInProof_38 p h0)
  obtain ⟨j, hj, hjT⟩ := algebraMapMemPow σR (matrixNatDegree Ψ p) hE 𝒰 g hgs hg matrixInProof_54 hsg
  obtain ⟨Y, hHahnSeriesIdentity, hOneIdentity_12⟩ := dualNumber_36 S L Ψ.natDegree p (fun i => pointArithmeticAction i) lam
  have hMatrixIdentity_216 : ∀ y ∈ Y, matrixInProof_54^[j] y = y := by
    intro y hy
    rw [← powIdentity_324]
    refine hHahnSeriesIdentity (matrixInProof_54 ^ j) (fun D => ?_) y hy
    obtain ⟨D', hD'⟩ := hjT _ hT (W D) ⟨D, rfl⟩
    refine ⟨D', ?_⟩
    funext i
    rw [powIdentity_324]
    exact (congrFun hD' i).symm
  have hSumEqZero : ∀ (D : Derivation S.E L L) (v : Fin p → S.E),
      (∀ b, ∑ a, lam b a • S.homogeneousRestrictScalars D ξ a = algebraMap S.E L (v b)) → ∀ b, v b = 0 := by
    intro D v hvImpl b
    obtain ⟨u', hu'⟩ := lamIdentity_32 lam v (S.homogeneousRestrictScalars D ξ) hvImpl
    have hk : ∀ b, ∑ a, lam b a • (fun a => S.homogeneousRestrictScalars D ξ a - algebraMap S.E L (u' a)) a = 0 := by
      intro b
      have h1 : ∑ a, lam b a • algebraMap S.E L (u' a) = algebraMap S.E L (v b) := by
        rw [← hu' b, map_sum]
        simp only [Algebra.smul_def, map_mul]
      simp only [smul_sub, Finset.sum_sub_distrib, hvImpl b, h1, sub_self]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 ((hlam L _).1 hk)
    have heImpl : ∀ i, ∃ hPowIdentity_124 : Derivation S.E L L, S.homogeneousRestrictScalars hPowIdentity_124 ξ = fun a => algebraMap S.E L (e i a) := by
      intro i
      rw [← hFromSpecIdentity]
      exact (S.derivationIff f P (e i)).2 ((hN (e i)).2 (Submodule.subset_span ⟨i, rfl⟩))
    choose hPowIdentity_124 hDi using heImpl
    have hconst : S.homogeneousRestrictScalars (D - ∑ i, c i • hPowIdentity_124 i) (S.G.map S.homogeneous (f.restrictScalars S.k) P) =
        fun a => algebraMap S.E L (u' a) := by
      rw [hFromSpecIdentity]
      change derivationInProof_40 S ξ (D - ∑ i, c i • hPowIdentity_124 i) = _
      rw [map_sub, map_sum]
      simp only [map_smul]
      change S.homogeneousRestrictScalars D ξ - ∑ i, c i • S.homogeneousRestrictScalars (hPowIdentity_124 i) ξ = _
      simp only [hDi]
      rw [hc]
      funext a
      simp
    have matrixCondition_95 := (hN u').1 ((S.derivationIff f P u').1 ⟨_, hconst⟩)
    have := (hlam S.E u').2 (by simpa using matrixCondition_95) b
    rw [← hu' b]
    simpa [smul_eq_mul] using this
  have hpos : 0 < Ψ.natDegree := hn
  let i0 : Fin Ψ.natDegree := ⟨0, hpos⟩
  have hμ : ∀ b, ∀ v : Fin Ψ.natDegree × Fin p → S.E, (∃ D, W D = fun i => algebraMap S.E L (v i)) →
      ∑ i, (fun i' => if i' = (i0, b) then (1 : S.E) else 0) i * v i = 0 := by
    rintro b v ⟨D, hD⟩
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine hSumEqZero D (fun b' => v (i0, b')) (fun b' => ?_) b
    have := congrFun hD (i0, b')
    change ∑ a, lam b' a • S.homogeneousRestrictScalars D (pointArithmeticAction 0) a = _ at this
    rwa [hValueNonneg_21] at this
  choose mulIdentity tb yb halg hrep using fun b => hOneIdentity_12 _ (hμ b)
  have hw0 : ∀ b D, ∑ i, (fun i' => if i' = (i0, b) then (1 : S.E) else 0) i • W D i =
      ∑ a, lam b a • S.homogeneousRestrictScalars D ξ a := by
    intro b D
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change ∑ a, lam b a • S.homogeneousRestrictScalars D (pointArithmeticAction 0) a = _
    rw [hValueNonneg_21]
  have hr : ∀ b D, ∑ a, lam b a • S.homogeneousRestrictScalars D ξ a = ∑ k, tb b k * D (yb b k) :=
    fun b D => (hw0 b D).symm.trans (hrep b D)
  let Z : Finset L := Finset.univ.biUnion fun b => Finset.univ.image (tb b) ∪ Finset.univ.image (yb b)
  obtain ⟨J, hJImpl, iooCarrier_6⟩ := jNePow_2 σR hToRingEquivDistinct matrixInProof_54 hMatrixEqAlgebraMap_2 Y hj hMatrixIdentity_216 Z (by
    intro z hz
    simp only [Z, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz
    obtain ⟨b, ⟨k, rfl⟩ | ⟨k, rfl⟩⟩ := hz
    · exact (halg b k).1
    · exact (halg b k).2)
  have ht : ∀ b k, matrixInProof_54^[J] (tb b k) = tb b k := fun b k => iooCarrier_6 _ (Finset.mem_biUnion.2
    ⟨b, Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
  have hy : ∀ b k, matrixInProof_54^[J] (yb b k) = yb b k := fun b k => iooCarrier_6 _ (Finset.mem_biUnion.2
    ⟨b, Finset.mem_univ _, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
  have hiterImpl : ∀ (J : ℕ) (D : Derivation S.E L L) a,
      S.homogeneousRestrictScalars ((conj S matrixInProof_54 σR hMatrixEqAlgebraMap_2)^[J] D) (pointArithmeticAction J) a = matrixInProof_54^[J] (S.homogeneousRestrictScalars D ξ a) := by
    intro J
    induction J with
    | zero => intro D a; simp [hValueNonneg_21]
    | succ J ih =>
      intro D a
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, ← hvs]
      rfl
  have hDerivation_13 : ∀ (J : ℕ) (D : Derivation S.E L L) x,
      ((conj S matrixInProof_54 σR hMatrixEqAlgebraMap_2)^[J] D) (matrixInProof_54^[J] x) = matrixInProof_54^[J] (D x) := by
    intro J
    induction J with
    | zero => intro D x; rfl
    | succ J ih =>
      intro D x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', conjIdentity_3,
        RingEquiv.symm_apply_apply, ih]
  have hMatrixEqLam_2 : ∀ (J : ℕ) b a (x : L), matrixInProof_54^[J] (lam b a • x) = lam b a • matrixInProof_54^[J] x := by
    intro J b a
    induction J with
    | zero => intro x; rfl
    | succ J ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact hLamIdentity_28 b a _
  have hfin : ∀ b (D' : Derivation S.E L L),
      ∑ a, lam b a • S.homogeneousRestrictScalars D' (pointArithmeticAction J) a = ∑ a, lam b a • S.homogeneousRestrictScalars D' ξ a := by
    intro b D'
    obtain ⟨D, rfl⟩ := (surjectiveConj S matrixInProof_54 σR hMatrixEqAlgebraMap_2).iterate J D'
    have e1 : ∑ a, lam b a • S.homogeneousRestrictScalars ((conj S matrixInProof_54 σR hMatrixEqAlgebraMap_2)^[J] D) (pointArithmeticAction J) a =
        (matrixInProof_54 ^ J) (∑ a, lam b a • S.homogeneousRestrictScalars D ξ a) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hiterImpl, powIdentity_324, hMatrixEqLam_2]
    rw [e1, hr b D, hr b, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, powIdentity_324, powIdentity_324, ht, ← hDerivation_13, hy]
  set δ := γ fun t => (S.arithmeticActionImpl σ ^ J) t - t with hδ
  have hLe_2 : δ = pointArithmeticAction J - ξ := by
    rw [hδ, ← map_sub]
    rfl
  have hMvPolynomialDistinct : S.StepSubmoduleSystemCondition P δ := by
    intro mvPolynomialInProof_1020 expInProof_154 D
    obtain ⟨c, hc⟩ := lamIdentity_52 lam mvPolynomialInProof_1020 (fun v hvImpl => expInProof_154 v ((hN v).2 (by
      have := (hlam S.E v).1 (fun b => by simpa [smul_eq_mul] using hvImpl b)
      simpa using this)))
    have hsub : ∀ a, S.homogeneousRestrictScalars D (pointArithmeticAction J - ξ) a = S.homogeneousRestrictScalars D (pointArithmeticAction J) a - S.homogeneousRestrictScalars D ξ a := fun a => by
      simp only [UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars, map_sub]
    have key : ∀ Z : Fin S.ω.g → L, ∑ a, (∑ b, c b • lam b) a • Z a = ∑ b, c b • ∑ a, lam b a • Z a := by
      intro Z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
      exact Finset.sum_comm
    rw [hLe_2, hc, key]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp only [hsub, smul_sub, Finset.sum_sub_distrib, hfin b D, sub_self, smul_zero]
  have hsubImpl_2 := hSub S K L P δ hP hMvPolynomialDistinct
  obtain ⟨t₀, ht₀⟩ := (hloc fun t => (S.arithmeticActionImpl σ ^ J) t - t).exists
  refine ⟨J, (S.arithmeticActionImpl σ ^ J) t₀ - t₀, hJImpl, fun t ht => hA.1 ht.1, ?_⟩
  intro q e hq h0
  exact hdenseImpl _ (hloc fun t => (S.arithmeticActionImpl σ ^ J) t - t) q e hq fun x hx => h0 x ⟨hx.1, hsubImpl_2 _ hx.2 _ ht₀⟩

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_2
