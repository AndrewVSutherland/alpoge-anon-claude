module
public import P.EffectiveFunctionFields.PrimitiveElementModels.AlgOfSizeOfDigitsFin

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra
open MvPolynomial Arithmetic.V.EffectiveForm MinimalPrimTheory

variable {E : FieldCharZeroCharZeroQuotData} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace ModelInProof
variable (M : ModelInProof g w)

attribute [local instance] mvPolynomialDim fractionRingMvPolynomial_3

def GenSubalgebraCondition (m : ℕ) (O : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w)) : Prop :=
  ∃ z : Fin m → gen w, Subalgebra.toSubmodule O = Submodule.span (MvPolynomial (Fin M.dim) ℚ) (Set.range z) ∧
    M.dimOfDigitsFin.FamImpl m fun i => (z i : E.K)

theorem subringToSubring (G : ℕ → ℕ) (hordBound : MvPolynomialSubringCondition_16 G) {m : ℕ} (hm : Bounded m M.metricStrictBound)
    {O O' : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w)} (hO : M.GenSubalgebraCondition m O) (hSubalgebraEqSubmodule : M.order ≤ O)
    (hO' : (O' : Set (gen w)) = multipliersInProof (arithmeticInProof_64 O (map (algebraMap ℤ ℚ) M.metricStrictBound))) :
    M.GenSubalgebraCondition (G m) O' := by
  obtain ⟨z, hz, hfam⟩ := hO
  let InjOnSubmoduleCondition : Subring E.K := O.toSubring.map (gen w).val.toRingHom
  have hOSubsetK : (InjOnSubmoduleCondition : Set E.K) = Subtype.val '' (O : Set (gen w)) := Subring.coe_map _ _
  have hspanImpl : (InjOnSubmoduleCondition : Set E.K) = Submodule.span (subalgebraInProof_16 M.ofDigitsFin) (Set.range fun i => (z i : E.K)) := by
    rw [hOSubsetK, M.submoduleEqSubtype z, ← hz]
    rfl
  have hint : ∀ x ∈ gen (Sum.elim M.ofDigitsFin fun i => (z i : E.K)), IsIntegral (subalgebraInProof_16 M.ofDigitsFin) x →
      aeval (R := ℤ) M.ofDigitsFin M.metricStrictBound * x ∈ InjOnSubmoduleCondition := by
    intro x hx hxi
    have hle : gen (Sum.elim M.ofDigitsFin fun i => (z i : E.K)) ≤ gen w := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨k | i, rfl⟩
      · rw [Sum.elim_inl, ← dimGenEqOfDigitsFin]; exact (M.dimGen k).2
      · exact (z i).2
    let xl : gen w := ⟨x, hle hx⟩
    have hmem : map (algebraMap ℤ ℚ) M.metricStrictBound • xl ∈ O := hSubalgebraEqSubmodule (M.algebraMapMemOrder (M.isIntegralMvPolynomial_2 (x := xl) hxi))
    rw [← SetLike.mem_coe, hOSubsetK]
    refine ⟨_, hmem, ?_⟩
    rw [Algebra.smul_def, IntermediateField.coe_mul, algebraMapEqAeval_6, aeval_map_algebraMap]
  obtain ⟨z₁, famInProof_46, hz'⟩ := hordBound M.dimOfDigitsFin m (fun i => (z i : E.K)) M.metricStrictBound InjOnSubmoduleCondition hfam hm M.aevalNeZero_3 hspanImpl hint
  let z' : Fin (G m) → E.K := z₁
  have hsetImpl : (Submodule.span (subalgebraInProof_16 M.ofDigitsFin) (Set.range z') : Set E.K) = Subtype.val '' (O' : Set (gen w)) := by
    rw [hO', ← M.multipliersEqAeval O M.metricStrictBound M.aevalNeZero_3]
    exact hz'
  have hex : ∀ i, ∃ y ∈ O', (y : E.K) = z' i := fun i => by
    have : z' i ∈ Submodule.span (subalgebraInProof_16 M.ofDigitsFin) (Set.range z') := Submodule.subset_span (Set.mem_range_self i)
    rw [← SetLike.mem_coe, hsetImpl] at this
    exact this
  choose isHomogeneousDvdCastRingHom hzlImpl hValuationIdentity_34 using hex
  have hzzImpl : (fun i => (isHomogeneousDvdCastRingHom i : E.K)) = z' := funext hValuationIdentity_34
  refine ⟨isHomogeneousDvdCastRingHom, ?_, hzzImpl ▸ (famInProof_46 : M.dimOfDigitsFin.FamImpl (G m) z')⟩
  apply SetLike.coe_injective
  apply Set.image_injective.mpr Subtype.val_injective
  rw [Subalgebra.coe_toSubmodule, ← hsetImpl, ← M.submoduleEqSubtype isHomogeneousDvdCastRingHom, hzzImpl]

theorem orderInProof_23 (G : ℕ → ℕ) (hR : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) {m : ℕ} (hdim : M.dim ≤ m)
    (hdegImpl : M.minimal.natDegree ≤ m) (hsize : G (2 * g + 1) ≤ m) : M.GenSubalgebraCondition m M.order := by
  have hpos : 0 < M.powerBasisFractionRing.dim := M.powerBasisFractionRing.dim_pos
  have hdim' : M.powerBasisFractionRing.dim ≤ m := M.dimEqMinimal ▸ hdegImpl
  have coeffInProof_54 : M.powerBasisFractionRing.dim ≤ g := M.dimEqMinimal ▸ M.size.2.2.2.2.2.1.1
  let z : Fin m → gen w := fun i => M.powerBasisFractionRing.basis ⟨i % M.powerBasisFractionRing.dim, Nat.mod_lt _ hpos⟩
  refine ⟨z, ?_, ?_, ?_, fun i => ?_⟩
  · rw [subalgebraEqSubmodule]
    congr 1
    apply Set.Subset.antisymm
    · rintro _ ⟨j, rfl⟩
      exact ⟨⟨j, by omega⟩, by simp only [z, Nat.mod_eq_of_lt j.2]⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, rfl⟩
  · show Fintype.card (Fin M.dim) ≤ m
    rw [Fintype.card_fin]; exact hdim
  · show Fintype.card (Fin m) ≤ m
    rw [Fintype.card_fin]
  · have hcoe : (z i : E.K) = M.aevalPrim ^ (i % M.powerBasisFractionRing.dim) := by
      simp only [z, PowerBasis.coe_basis, genIdentity_13, IntermediateField.coe_pow, genEqAevalPrim]
    have hi : i % M.powerBasisFractionRing.dim ≤ 2 * g + 1 := by
      have := Nat.mod_lt (i : ℕ) hpos; omega
    have h := algOfSize_4 hsize (M.algOfSizeOfDigitsFin_2 G hR hi)
    rw [← hcoe] at h
    exact h

theorem algebraMapLePow_6 : (map (algebraMap ℤ ℚ) M.metricStrictBound).totalDegree ≤ 8 * g ^ 2 :=
  (Finset.sup_mono (support_map_subset _ _)).trans M.boundedDegree_40.1

theorem ofDigitsFinBound : subalgebraInProof_16 M.ofDigitsFin ≤ subalgebraInProof_16 w := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨k, rfl⟩
  show M.ofDigitsFin k ∈ Algebra.adjoin ℚ (Set.range w)
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨map (algebraMap ℤ ℚ) (M.base k), by
    show aeval w (map (algebraMap ℤ ℚ) (M.base k)) = M.ofDigitsFin k
    rw [aeval_map_algebraMap]; rfl⟩

theorem isIntegralInProof_80 {x : E.K} (hx : IsIntegral (subalgebraInProof_16 M.ofDigitsFin) x) :
    IsIntegral (subalgebraInProof_16 w) x := by
  simpa using IsIntegral.map_of_comp_eq (Subalgebra.inclusion M.ofDigitsFinBound).toRingHom (RingHom.id E.K)
    (RingHom.ext fun _ => rfl) hx

theorem isIntegralOfDigitsFin_3 (l : ι) : IsIntegral (subalgebraInProof_16 M.ofDigitsFin) (w l) := by
  have h1 : IsIntegral (subalgebraInProof_16 M.ofDigitsFin) ((M.lead : E.K) * w l) := by
    refine ⟨(M.eqn l).map ((M.mvPolynomialDim_4 : MvPolynomial (Fin M.dim) ℚ →+* subalgebraInProof_16 M.ofDigitsFin).comp
      (map (algebraMap ℤ ℚ))), (M.eqnMonic_2 l).map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hc : (algebraMap (subalgebraInProof_16 M.ofDigitsFin) E.K).comp ((M.mvPolynomialDim_4 : MvPolynomial (Fin M.dim) ℚ →+*
        subalgebraInProof_16 M.ofDigitsFin).comp (map (algebraMap ℤ ℚ))) = (aeval (R := ℤ) M.ofDigitsFin).toRingHom :=
      RingHom.ext fun p => by
        show ((M.mvPolynomialDim_4 (map (algebraMap ℤ ℚ) p) : subalgebraInProof_16 M.ofDigitsFin) : E.K) = aeval M.ofDigitsFin p
        rw [aevalIdentity_392, aeval_map_algebraMap]
    rw [hc]
    have := (M.evalAeval_2 (M.eqn l) _).mp (M.hEqnMembership l)
    simpa [nsmul_eq_mul] using this
  have h3 := (isIntegral_algebraMap (R := subalgebraInProof_16 M.ofDigitsFin) (A := E.K)
    (x := algebraMap ℚ (subalgebraInProof_16 M.ofDigitsFin) ((M.lead : ℚ)⁻¹))).mul h1
  have hNeInProof : (M.lead : E.K) ≠ 0 := by exact_mod_cast M.hLeadPos.ne'
  have heq : algebraMap (subalgebraInProof_16 M.ofDigitsFin) E.K (algebraMap ℚ (subalgebraInProof_16 M.ofDigitsFin) ((M.lead : ℚ)⁻¹)) *
      ((M.lead : E.K) * w l) = w l := by
    rw [← IsScalarTower.algebraMap_apply, map_inv₀, map_natCast, ← mul_assoc, inv_mul_cancel₀ hNeInProof, one_mul]
  rwa [heq] at h3

theorem isIntegralOfDigitsFin {x : E.K} (hx : IsIntegral (subalgebraInProof_16 w) x) :
    IsIntegral (subalgebraInProof_16 M.ofDigitsFin) x := by
  let T : Subalgebra (subalgebraInProof_16 M.ofDigitsFin) E.K := Algebra.adjoin (subalgebraInProof_16 M.ofDigitsFin) (Set.range w)
  have : Algebra.IsIntegral (subalgebraInProof_16 M.ofDigitsFin) T :=
    Algebra.IsIntegral.adjoin (by rintro _ ⟨l, rfl⟩; exact M.isIntegralOfDigitsFin_3 l)
  have hle : ∀ a ∈ subalgebraInProof_16 w, a ∈ T := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap q =>
      rw [IsScalarTower.algebraMap_apply ℚ (subalgebraInProof_16 M.ofDigitsFin) E.K]
      exact T.algebraMap_mem _
    | add x y _ _ hx hy => exact T.add_mem hx hy
    | mul x y _ _ hx hy => exact T.mul_mem hx hy
  let φ : subalgebraInProof_16 w →+* T :=
    { toFun := fun a => ⟨a, hle a a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have hxTImpl : IsIntegral T x := IsIntegral.map_of_comp_eq φ (RingHom.id E.K) (RingHom.ext fun _ => rfl) hx
  exact isIntegral_trans x hxTImpl

end ModelInProof
end Arithmetic.EffectiveAlgebra
