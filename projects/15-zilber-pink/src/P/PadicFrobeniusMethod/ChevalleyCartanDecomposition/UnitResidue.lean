import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.DetLeSubgroup
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.SubmoduleMatrixSubalgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open PureShimuraBounds.subalgebraInProof_2 (argInProof_2 subgroupInProof Sc subgroupBound existsSubgroupNatAbs existsSubgroupIsUnit existsSubgroupIsUnit_2 existsSubgroupIsUnit_3 existsIsUnitFactorial_6 submoduleMemPow)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open PureShimura.ChevalleyGroups.SumReverseKaTheory
theorem _root_.PureShimuraBounds.subalgebraInProof_2.idealMemAdjoin : argInProof_2 (subgroupInProof · 4) IsOfFinAddOrderLinearIndependent rfl := by
  intro n l H σ R₀ hR sz
  have hT := subgroupBound hR sz
  obtain ⟨c₀, _, hc₀⟩ := existsSubgroupIsUnit_2 σ sz hT.1
  choose op hopImpl hValueEqZero_15 using σ.topInProof
  have hRingHomIdentity_3 : ∀ i, PureShimura.isKillingDistinct H.L ℤ i (op i) ≠ 0 := fun i h => hValueEqZero_15 i (by
    have : PureShimura.isKillingDistinct H.L ℝ i (op i) = ((PureShimura.isKillingDistinct H.L ℤ i (op i) : ℤ) : ℝ) := by simp [PureShimura.isKillingDistinct]
    rw [this, h, Int.cast_zero])
  obtain ⟨c1, _, hc1⟩ : ∃ c1 ≤ subgroupInProof R₀ 3, ∀ i : Fin n, (PureShimura.isKillingDistinct H.L ℤ i (op i)).natAbs ≤ c1 :=
    ⟨_, le_rfl, fun i => (sz.isKillingDistinct _ _).mapDomainEqDegree hT.1 ((by omega : 4 ≤ R₀).trans (Nat.le_self_pow (by omega) R₀))⟩
  refine ⟨c₀ + c1 + 2, by beta_reduce; omega, by omega, fun Λ O _ I _ _ ok => ?_⟩
  have hu : IsUnit (((c₀ + c1 + 2).factorial : ℕ) : O) := ok.unit'
  have γ : StdIsUnitSepKaData H O := let δ := hc₀ _ (by omega) O hu; ⟨δ.1, δ.2, δ.3, δ.4, δ.5⟩
  have hκ : ∀ i, H.wt i ≠ 0 → IsUnit (PureShimura.isKillingDistinct H.L O i (op i)) := fun i _ => by
    have : PureShimura.isKillingDistinct H.L O i (op i) = ((PureShimura.isKillingDistinct H.L ℤ i (op i) : ℤ) : O) := by simp [PureShimura.isKillingDistinct]
    rw [this]
    exact isUnitIdentity hu (hRingHomIdentity_3 i) ((hc1 i).trans (by omega))
  refine ⟨fun t₀ ht₀ hreg g hg hcg => subringEqMul_7 γ hopImpl hκ t₀ ht₀ hreg g hg hcg, fun y₀ y hy0 hu' hy => ?_⟩
  exact existsSubring_14 I (Ring.mul_inverse_cancel _ γ.two) y₀ y hy0 hu' hy
end PureShimura.ChevalleyGroups
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open PureShimuraBounds.subalgebraInProof_2 (argInProof_2 subgroupInProof Sc subgroupBound existsSubgroupNatAbs existsSubgroupIsUnit existsSubgroupIsUnit_2 existsSubgroupIsUnit_3 existsIsUnitFactorial_6 submoduleMemPow)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Decompositions (ProjectiveVarietiesCondition diagonalFMembershipDiagonal StdIsUnitSepKaData subringPadicAlgCl)
open IsLocalRing PowerSeries
theorem _root_.PureShimuraBounds.subalgebraInProof_2.existsSubgroupIsUnit_4 {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} (σ : Std H) {R₀ : ℕ} (hR : PureShimuraBounds.ContainsSpecialLinearImpl R₀) (sz : Sc R₀ H.L) : ∃ c ≤ subgroupInProof R₀ 3 + subgroupInProof R₀ 4, 0 < c ∧ ∀ c', c ≤ c' → ∀ (k : Type) [Field k], IsUnit (c'.factorial : k) →
    StdIsUnitSepData H k ∧ StdIsUnitSepKaData H k ∧ ∀ Λ, SubringIsUnitCondition_3 H k Λ :=
  let ⟨c, p, a, b⟩ := existsSubgroupIsUnit σ sz (PureShimuraBounds.subalgebraInProof_2.rBound_8 hR); let ⟨d, q, _, e⟩ := PureShimuraBounds.subalgebraInProof_2.idealMemAdjoin n l H σ R₀ hR sz
  ⟨c + d, add_le_add p q, by omega, fun c' f k _ u => ⟨(b c' (by omega) k u).1, (b c' (by omega) k u).2, fun Λ =>
    e Λ k⟦X⟧ _ (Decompositions.subringInProof_78 (Decompositions.isUnitFactorial (by omega) (map_natCast (C : k →+* k⟦X⟧) c'.factorial ▸ u.map (C : k →+* k⟦X⟧))))⟩⟩
open PureShimuraBounds.subalgebraInProof_2 (existsSubgroupIsUnit_4)
theorem _root_.PureShimuraBounds.subalgebraInProof_2.ssImpl : argInProof_2 (subgroupInProof · 5) SSImpl rfl := fun n l H σ R₀ hR sz => by
  have hT := subgroupBound hR sz
  obtain ⟨c, _, c0, hc⟩ := existsSubgroupIsUnit_4 σ hR sz
  refine ⟨c, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ k _ _ ok => ?_⟩
  obtain ⟨γ, δ, coeffIffRange⟩ := hc c le_rfl k ok.unit'
  exact ⟨fun g => γ.mvPolynomialEqMul_2 δ (coeffIffRange Λ), fun y h => valuationIdentityIdentity_5 γ.two ▸ γ.existsSubringSubmodule δ (coeffIffRange Λ) h,
    fun t a t' b h c e => (γ.mulIdentity_572 δ a b c e).imp fun s f => ⟨γ.gMemTop f.1, f.2⟩⟩
end PureShimura.ChevalleyGroups
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open PureShimuraBounds.subalgebraInProof_2 (argInProof_2 subgroupInProof Sc subgroupBound existsSubgroupNatAbs existsSubgroupIsUnit existsSubgroupIsUnit_2 existsSubgroupIsUnit_3 existsIsUnitFactorial_6 submoduleMemPow)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Decompositions (ProjectiveVarietiesCondition diagonalFMembershipDiagonal StdIsUnitSepKaData subringPadicAlgCl)
open PureShimuraBounds.subalgebraInProof_2 (existsSubgroupIsUnit_4)
open IsLocalRing MvPolynomial
theorem _root_.PureShimuraBounds.subalgebraInProof_2.fderivIdentity : argInProof_2 (subgroupInProof · 5) IdealValuationSubringCondition rfl := fun n l H σ R₀ hR sz => by
  have hT := subgroupBound hR sz
  classical
  obtain ⟨c1, _, c0, h1⟩ := existsSubgroupIsUnit_4 σ hR sz
  obtain ⟨c2, _, -, h2⟩ := existsSubgroupIsUnit σ sz hT.1
  replace h2 := h2 (c1 + c2) le_add_self
  have ex : ∀ (k : Type) [Field k] [IsAlgClosed k], IsUnit ((c1 + c2).factorial : k) → ∀ y : MatrixMvPolynomialCondition n k, ∃ t, InlCondition H y t := fun k _ _ u y =>
    let ⟨γ, δ, coeffIffRange⟩ := h1 _ le_self_add k u; let ⟨_, a, b⟩ := γ.submoduleMembership_42 δ (coeffIffRange ⊤) y; σ.rep a b
  let A := MvPolynomial (Fin n) ℤ
  let K := AlgebraicClosure (FractionRing A)
  have u0 : IsUnit ((c1 + c2).factorial : K) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have hValuePos_30 := (h2 K u0).1
  obtain ⟨t, ht⟩ := ex K u0 (algebraMap A K ∘ X)
  obtain ⟨Ψ, hΨ⟩ : polynomialMvPolynomial_6 (σ.tailIdentitySubalgebraEnd (Λ := ⊤)).toFinset t ∈ Set.range (map (algebraMap A K)) := mem_range_map_iff_coeffs_subset.2 fun z hz => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hz
    obtain ⟨r, hr⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := FractionRing A) ((polynomialMvPolynomial_6 (σ.tailIdentitySubalgebraEnd (Λ := ⊤)).toFinset t).coeff m)).2 fun τ => by
      have := ht.map τ.toRingEquiv.toRingHom hValuePos_30.two
      rw [show τ.toRingEquiv.toRingHom ∘ algebraMap A K ∘ X = algebraMap A K ∘ X from funext fun i => τ.commutes (algebraMap A _ (X i))] at this
      exact (coeff_map τ.toRingEquiv.toRingHom _ m).symm.trans (congrArg (·.coeff m) ((ringHomMapMulVecEq_2 _ _ _).trans (ht.toPIdentity hValuePos_30 this)))
    obtain ⟨a, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (x := r)).1 (isIntegral_algebraMap_iff.1 (show IsIntegral A (algebraMap _ K r) by
      have := ringHomMapMulVecEq_2 (integralClosure A K).val.toRingHom (σ.tailIdentitySubalgebraEnd (Λ := ⊤)).toFinset fun j => ⟨t j, by
        obtain ⟨b, e⟩ := σ.base.1 j
        exact singleIdentity_61 j t ▸ e ▸ ht.int _ hValuePos_30.toTwoFamGenSymData b⟩
      exact (((coeff_map _ _ m).symm.trans (congrArg (·.coeff m) this)).trans hr.symm) ▸ Subtype.prop _))
    exact ⟨a, hr⟩
  have key : ∀ (k : Type) [Field k], IsUnit ((c1 + c2).factorial : k) → ∀ (y : MatrixMvPolynomialCondition n k) s, InlCondition H y s →
      map (eval₂Hom (Int.castRingHom k) y) Ψ = polynomialMvPolynomial_6 (σ.tailIdentitySubalgebraEnd (Λ := ⊤)).toFinset s := fun k _ u y s hs => by
    obtain ⟨K', _, _, ι, i⟩ : ∃ (K' : Type) (_ : Field K') (_ : IsAlgClosed K') (ι : MvPolynomial (k ⊕ Fin n) ℤ →+* K'), Function.Injective ι :=
      ⟨AlgebraicClosure (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)), inferInstance, inferInstance,
        (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).comp (algebraMap _ _), (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).injective.comp
          (IsFractionRing.injective _ (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)))⟩
    obtain ⟨O, β, lam, b1Impl, b2Impl⟩ := lamEqResidue (eval₂Hom (Int.castRingHom k) (Sum.elim id y)) (fun a => ⟨X (Sum.inl a), eval₂_X _ _ _⟩) ι i
    obtain ⟨e, he⟩ := algebraMapEqF_2 (ι.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom) (i.comp (rename_injective _ Sum.inr_injective))
    let β' := β.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom
    replace he : e.comp (algebraMap A K) = O.subtype.comp β' := he.trans (RingHom.ext fun a => (b1Impl _).symm)
    have hl : lam.comp (eval₂Hom (Int.castRingHom k) y) = (residue O).comp β' := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      simpa [β'] using b2Impl (X (Sum.inr i))
    obtain ⟨γ, δ⟩ := h2 O (isUnit_of_map_unit (residue O) _ (by rw [map_natCast, ← map_natCast lam]; exact u.map lam))
    obtain ⟨t₀, t1, t2⟩ := InlCondition.val δ (y := β' ∘ X) (by
      have := ht.map e hValuePos_30.two
      rwa [← Function.comp_assoc, ← RingHom.coe_comp, he] at this)
    have t3Impl := t2.map (residue O) γ.two
    rw [← Function.comp_assoc, ← RingHom.coe_comp, ← hl, show lam.comp _ ∘ X = lam ∘ y from funext fun i => by simp] at t3Impl
    refine map_injective lam lam.injective ?_
    rw [MvPolynomial.map_map, hl, ← MvPolynomial.map_map, MvPolynomial.map_injective _ O.subtype_injective
      (show MvPolynomial.map O.subtype (MvPolynomial.map β' Ψ) = MvPolynomial.map O.subtype (polynomialMvPolynomial_6 (σ.tailIdentitySubalgebraEnd (Λ := ⊤)).toFinset t₀) by
        rw [MvPolynomial.map_map, ← he, ← MvPolynomial.map_map, hΨ, ringHomMapMulVecEq_2, ringHomMapMulVecEq_2, t1]), ringHomMapMulVecEq_2, ringHomMapMulVecEq_2]
    exact (hs.map lam (h2 k u).1.two).toPIdentity (γ.map (residue O)) t3Impl
  refine ⟨c1 + c2, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun _ => ⟨Ψ.coeffs, fun k _ ok => ?_⟩⟩
  have γ := (h2 k ok.unit').1
  refine ⟨fun P hP g hg y => ?_, fun y y' a a' e => ?_⟩
  · obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hP
    let φ := algebraMap k (AlgebraicClosure k)
    have u : IsUnit ((c1 + c2).factorial : AlgebraicClosure k) := map_natCast φ _ ▸ ok.unit'.map φ
    obtain ⟨s, f, f1, f2⟩ := ex _ u (φ ∘ (g *ᵥ y))
    have := congrArg (·.coeff m) ((key _ u _ s ⟨f, f1, f2⟩).trans (key _ u (φ ∘ y) s ⟨_, mul_mem f1 (mapMatrixMemTop φ γ.two ((valuationIdentityIdentity_5 γ.two).le hg)), by
      rwa [← mulVec_mulVec, mapMatrixIdentity_7]⟩).symm)
    rw [coeff_map, coeff_map] at this
    refine φ.injective ?_
    rw [map_aeval, map_aeval, RingHom.ext_int (φ.comp _) (Int.castRingHom _)]
    exact this
  obtain ⟨s, hs⟩ := σ.existsBaseDiagonalIdentity (y := y) a
  obtain ⟨s', hs'⟩ := σ.existsBaseDiagonalIdentity (y := y') a'
  obtain ⟨ω, oneMemPow, powBoundInProof⟩ := existsAevalElim (by simp) ((key k ok.unit' y' s' ⟨1, one_mem _, y', a', by simp, hs'⟩).symm.trans
    ((MvPolynomial.ext _ _ fun m => by
      rw [coeff_map, coeff_map]
      exact (em (Ψ.coeff m = 0)).elim (fun z => by simp [z]) fun z => (e _ (coeff_mem_coeffs m z)).symm).trans
      (key k ok.unit' y s ⟨1, one_mem _, y, a, by simp, hs⟩)))
  obtain ⟨g, g1, w, g2, rfl⟩ := γ.existsSubring (Λ := ⊤) (by simpa using oneMemPow)
  obtain ⟨g', -, continuousLinearMapInProof, -⟩ := γ.mulEqOne g1
  refine ⟨g, γ.gMemTop ⟨g1, w, g2, by simpa using oneMemPow⟩, sub_eq_zero.1 (γ.inj ?_)⟩
  rw [subIdentity, (γ.submoduleBound_2 g1).1.singleIdentity_3 continuousLinearMapInProof, hs, hs', show g * ringHomEqSupport H s = ringHomEqSupport H s' * g from Matrix.ext fun p q => ?_, mul_assoc, continuousLinearMapInProof, mul_one, sub_self]
  rw [ringHomEqSupport, ringHomEqSupport, mul_diagonal, diagonal_mul, mul_comm]
  exact (em (H.wt p = w (H.wt q))).elim (fun z => by rw [z]; exact congrArg (· * _) (powBoundInProof _).symm) fun z => by rw [g2 p q z, mul_zero, mul_zero]
end PureShimura.ChevalleyGroups
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open PureShimuraBounds.subalgebraInProof_2 (argInProof_2 subgroupInProof Sc subgroupBound existsSubgroupNatAbs existsSubgroupIsUnit existsSubgroupIsUnit_2 existsSubgroupIsUnit_3 existsIsUnitFactorial_6 submoduleMemPow)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Decompositions (ProjectiveVarietiesCondition diagonalFMembershipDiagonal StdIsUnitSepKaData subringPadicAlgCl)
open PureShimuraBounds.subalgebraInProof_2 (existsSubgroupIsUnit_4)
open IsLocalRing
theorem _root_.PureShimuraBounds.subalgebraInProof_2.powDvdIdeal : argInProof_2 (subgroupInProof · 5) ForAllDataIsLocalRingCondition rfl := fun n l H σ R₀ hR sz => by
  have hT := subgroupBound hR sz
  obtain ⟨c1, _, c0, h1⟩ := existsSubgroupIsUnit_4 σ hR sz
  obtain ⟨c2, _, -, h2⟩ := existsSubgroupIsUnit σ sz hT.1
  refine ⟨c1 + c2, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ O _ _ _ _ τ e ζ ok euImpl pr z1Impl t1 t2 g hg hn => ?_⟩
  obtain ⟨γ, δ⟩ := h2 _ le_add_self O ok.unit'
  obtain ⟨γ', δ', coeffIffRange⟩ := h1 _ le_self_add _ (map_natCast (residue O) _ ▸ ok.unit'.map (residue O))
  have t3Impl : (RingHom.id _).comp (residue O) = (residue O).comp τ := RingHom.ext fun a => (Ideal.Quotient.eq.2 (t2 a)).symm
  have e0 : (e : ResidueField O) ≠ 0 := (map_natCast (residue O) _ ▸ euImpl.map (residue O)).ne_zero
  have : NeZero e := ⟨fun f => e0 (by simp [f])⟩
  rw [← rangeIdentity_38] at hn
  obtain ⟨h, a1, _, a2, u, a3, a4Impl, ackBound_2⟩ := γ'.mvPolynomialEqMul_2 δ' (coeffIffRange Λ) (mapMatrixMemTop _ γ.two hg)
  obtain ⟨z, -, rfl⟩ := Decompositions.coeffIff.1 a2
  obtain ⟨-, b1Impl, b2Impl⟩ := γ'.uIdentity_11 (one_mem _) (pow_mem a2 e) (pow_mem a3 e) (by
    have q : ∀ m, dNotMemAdjoin (RingHom.id _) ((residue O).mapMatrix g) m = (residue O).mapMatrix g ^ m := fun m =>
      m.rec rfl fun m ih => by rw [dNotMemAdjoin, ih, pow_succ']; rfl
    rw [one_mul, ← Commute.mul_pow ackBound_2, ← (γ'.lieInProof_4 a1).1.mul_left_inj, ← (SemiconjBy.pow_right a4Impl e).eq, ← q, ← mapMatrixIdentity_20 t3Impl, hn, map_one, mul_one, one_mul])
  obtain rfl : u = 1 := sub_eq_zero.1 (mEqZero_3 (H := H) (S := Λ) (ν := 1) fun j => j.rec (γ'.lamIff.1 a3).2 fun j ih => by
    have := subringInProof_39 (mulLeMax_3 (Decompositions.addMemMvPolynomialMem Λ) (sum_mem fun i (_ : i ∈ Finset.range e) => (γ'.lamIff.1 (pow_mem a3 i)).2) ih) (show j + 1 ≤ _ by omega)
    rwa [Finset.sum_sub_distrib, sub_mul, geom_sum_mul, b2Impl, sub_self, zero_sub, neg_mem_iff, Finset.sum_const, Finset.card_range, smul_mul_assoc,
      one_mul, ← Nat.cast_smul_eq_nsmul (ResidueField O), Submodule.smul_mem_iff _ e0] at this)
  choose ν _ hν using fun j => pr.eq_pow_of_pow_eq_one (ξ := (z j).1) (by
    obtain ⟨b, f⟩ := σ.base.1 j
    simpa [Decompositions.logBound_4, diagonal_pow, f, Decompositions.singleIdentity_13] using congrFun₂ b1Impl b b)
  replace a1 := gEqSubtype _ γ.two residue_surjective a1
  obtain ⟨h, a1, rfl⟩ := a1
  have z2Impl : Units.map τ ζ = ζ := Units.ext (Units.mul_inv_eq_one.1 (sub_eq_zero.1 ((isUnit_of_map_unit (residue O) _ (by
      have : residue O (τ ζ * ζ⁻¹.1) = 1 := by rw [map_mul, ← RingHom.comp_apply _ τ, ← t3Impl, RingHom.id_comp, ← map_mul, ζ.mul_inv, map_one]
      simpa only [map_sum, map_pow, this, one_geom_sum] using e0.isUnit)).mul_right_eq_zero.1 ((geom_sum_mul (τ ζ * ζ⁻¹.1) e).trans (by
        rw [mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, z1Impl]; simp)))))
  obtain ⟨d, d1, d2, d3, mulLePow⟩ : ∃ d, d = H.finrankEqSubmodule (fun j => ν j) ζ ∧ d ∈ G H Λ ⊤ ∧ τ.mapMatrix d = d ∧ d ^ e = 1 :=
    ⟨_, rfl, gMembership (Decompositions.subringMembership_5 _ _), by rw [mapMatrixEqUnits, z2Impl], by rw [univIdentitySupIdentityEq, z1Impl, singleIdentity_10]⟩
  obtain ⟨d', valuationIdentity_8, valueEqZero_18, -⟩ := γ.mulEqOne d2
  obtain ⟨k, k1Impl, -, k2Impl⟩ := γ.mulEqMapMatrix δ (maximalIdeal O) τ (fun a b => by simpa using add_mem (t2 a) b) (γ.submoduleBound_2 d2).1 valueEqZero_18
    (fun _ a => submoduleMembership_10 (γ.submoduleBound_2 d2).2 a (Decompositions.addMemMvPolynomialMem Λ)) (mul_mem hg valuationIdentity_8) (fun A _ _ J ρ sj r1 _ addBound zMod_4 y y1Impl p p' p1 p2 => by
      have hAlgebraMapIdentity_133 := γ.map (algebraMap O A)
      have s2 := mapMatrixMemTop (algebraMap O A) γ.two d2
      have s3Impl := congrArg (algebraMap O A).mapMatrix d3
      have s4Impl := congrArg (algebraMap O A).mapMatrix mulLePow
      have cardGt := mapMatrixIdentity_21 (g := (algebraMap O A).mapMatrix g) ρ p1 e
      rw [p2, ← mapMatrixIdentity_20 r1, hn, map_one, mul_one, show ρ ^ e = 1 from RingHom.ext (sj.forall.2 fun a => by
        rw [RingHom.coe_pow, ← Function.Semiconj.iterate_right (fun a => (RingHom.congr_fun r1 a).symm) e a, ← RingHom.coe_pow, t1]; rfl)] at cardGt
      rw [ofRealIdentity_4, ← r1, ← ofRealIdentity_4] at s3Impl
      rw [map_pow, map_one] at s4Impl
      generalize (algebraMap O A).mapMatrix d = D at *
      let S : ℕ → MatrixMvPolynomialCondition n A := fun m => m.rec 0 fun _ v => y + D *ᵥ (ρ ∘ v)
      have S1 : ∀ m, S m ∈ submoduleInProof_336 H Λ J ∧ dNotMemAdjoin ρ ((1 + ad H.L A y) * D) m = (1 + ad H.L A (S m)) * D ^ m := fun m =>
        m.rec ⟨zero_mem _, by simp [dNotMemAdjoin, S, valueEqZero]⟩ fun m ih =>
          have a := submoduleMembership_69 ρ zMod_4 (fun _ a => submoduleMembership_10 (hAlgebraMapIdentity_133.submoduleBound_2 s2).2 a (Decompositions.addMemMvPolynomialMem Λ)) ih.1
          ⟨add_mem y1Impl a, by
            rw [dNotMemAdjoin, ih.2, map_mul, map_pow, s3Impl, map_add, map_one, algebraMapIdentity_2, mul_assoc, ← mul_assoc D, mul_add, (hAlgebraMapIdentity_133.submoduleBound_2 s2).1, mul_one,
              ← one_add_mul, ← mul_assoc, ← mul_assoc, coeffEqConstantCoeff_4 addBound y1Impl a, mul_assoc, pow_succ']⟩
      have S2Impl : S e = 0 := hAlgebraMapIdentity_133.inj (add_eq_left.1 (((S1 e).2.trans (by rw [s4Impl, mul_one])).symm.trans (cardGt.trans p1)))
      obtain ⟨r, hr⟩ := (map_natCast (algebraMap O A) e ▸ euImpl.map (algebraMap O A)).exists_left_inv
      have NumberFieldIndepConditionCondition := (Finset.sum_range_succ S e).symm.trans (Finset.sum_range_succ' S e)
      rw [S2Impl, show S 0 = 0 from rfl, add_zero, add_zero] at NumberFieldIndepConditionCondition
      refine ⟨-r • ∑ m ∈ Finset.range e, S m, Submodule.smul_mem _ _ (sum_mem fun m _ => (S1 m).1), ?_⟩
      rw [show ρ ∘ (-r • ∑ m ∈ Finset.range e, S m) = -r • ∑ m ∈ Finset.range e, ρ ∘ S m from funext fun i => by
        simp [left_inv_eq_right_inv (show ρ r * e = 1 by rw [← map_natCast ρ, ← map_mul, hr, map_one]) ((mul_comm _ _).trans hr)],
        mulVec_smul, mulVec_sum, NumberFieldIndepConditionCondition]
      simp only [S, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_add, ← Nat.cast_smul_eq_nsmul A, smul_smul, neg_mul, hr]
      module) a1 (idealIff_2.2 (show (residue O).mapMatrix _ = (residue O).mapMatrix _ by
        rw [map_mul, map_mul, a4Impl, mul_one, ofRealIdentity_4, ← t3Impl, d1, mapMatrixEqUnits, Decompositions.logBoundIdentity_2]
        exact congrArg (Decompositions.logBound_4 H · * _) (funext fun j => Units.ext (by simp [← hν]))))
  exact ⟨k, k1Impl, _, d1 ▸ k2Impl⟩
end PureShimura.ChevalleyGroups
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open PureShimuraBounds.subalgebraInProof_2 (argInProof_2 subgroupInProof Sc subgroupBound existsSubgroupNatAbs existsSubgroupIsUnit existsSubgroupIsUnit_2 existsSubgroupIsUnit_3 existsIsUnitFactorial_6 submoduleMemPow)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Decompositions (ProjectiveVarietiesCondition diagonalFMembershipDiagonal StdIsUnitSepKaData subringPadicAlgCl)
open IsLocalRing MvPolynomial PureShimura.E.ComapLtComapOfRootMemSdiffMonotoneTheory
theorem _root_.PureShimuraBounds.subalgebraInProof_2.valuationLtOne_14 : argInProof_2 (subgroupInProof · 4) ForAllDataIsLocalRingCondition_2 rfl := fun n l H σ R₀ hR sz => by
  have hT := subgroupBound hR sz
  obtain ⟨c1, _, c0, h1⟩ := existsSubgroupIsUnit σ sz hT.1
  obtain ⟨c2, _, h2⟩ := existsSubgroupIsUnit_3 σ sz hT.1
  refine ⟨c1 + c2, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ O _ _ _ _ _ τ q θ hq ok t1 aut fromBlocksIdentity g hg => ?_⟩
  obtain ⟨γ, δ⟩ := h1 _ le_self_add O ok.unit'
  have μ := h2 _ le_add_self _ (map_natCast (residue O) _ ▸ ok.unit'.map (residue O))
  have γ' := γ.map (residue O)
  obtain ⟨θ', e⟩ := aut.1.exists_right_inv
  have mvPolynomialIff : ∀ {A : Type} [CommRing A] (φ : O →+* A), φ.mapMatrix θ ∈ intermediateFieldAlgebraicClosure H A Λ ∧ φ.mapMatrix θ ∈ intermediateFieldAlgebraicClosure H A (Λ : Set _)ᶜ := fun φ =>
    ⟨mulIff_4.2 fun a b p q => (congrArg φ (by_contra fun z => p ((fromBlocksIdentity a b z).2 q))).trans (map_zero φ),
      mulIff_4.2 fun a b p q => (congrArg φ (by_contra fun z => q ((fromBlocksIdentity a b z).1 (not_not.1 p)))).trans (map_zero φ)⟩
  have fr : ∀ h : FlipCondition n O, ((residue O).mapMatrix h).map (· ^ q) = (residue O).mapMatrix (τ.mapMatrix h) := fun h =>
    Matrix.ext fun a b => (map_pow _ _ _).symm.trans (Ideal.Quotient.eq.2 (t1 _)).symm
  have e1 : (residue O).mapMatrix θ * (residue O).mapMatrix θ' = 1 := by rw [← map_mul, e, map_one]
  have := γ'.isPrimeIffEval (Λ := Λ)
  obtain ⟨_, a1, a2⟩ := existsMatrixEtale γ'.mulEqOne (⨅ a ∈ G H Λ ⊤, RingHom.ker (ev (.id _) a)) (fun A => ⟨fun a f b => (iInf₂_le A a : _ ≤ RingHom.ker _) b,
    fun a => γ'.nontrivialTensorProduct (δ.map (residue O)) μ fun f b => a f (by simpa only [Ideal.mem_iInf, RingHom.mem_ker] using b)⟩) hq e1 (fun a b => by
      obtain ⟨h, c, rfl⟩ := gEqSubtype (residue O) γ.two residue_surjective b
      exact γ'.mulMemTop_4 (δ.map (residue O)) μ (mapMatrixInProof_6 (residue O) aut.2) e1 (mvPolynomialIff (residue O)).1 (mvPolynomialIff (residue O)).2
        (by rw [fr]; exact mapMatrixMemTop _ γ.two (mapMatrixMemTop τ γ.two c))) (mapMatrixMemTop (residue O) γ.two hg)
  obtain ⟨h, a3, rfl⟩ := gEqSubtype (residue O) γ.two residue_surjective a1
  obtain ⟨r, r1, -, r2⟩ := γ.mulEqMapMatrix δ (maximalIdeal O) (g := g * θ) τ (fun a b => by simpa using add_mem (t1 a) (Ideal.pow_mem_of_mem _ b q (by omega)))
    aut.2 e (mvPolynomialIff (.id O)).1 (by rwa [mul_assoc, e, mul_one]) (fun A _ _ J ρ sj s1 s2 _ s4Impl y y1Impl _ _ _ _ => by
      have := Module.Finite.of_surjective (Algebra.linearMap O A) sj
      have z : ∀ a ∈ maximalIdeal O, ∀ v : (submoduleInProof_336 H Λ J).restrictScalars O, a • v = 0 := fun a b v =>
        Subtype.ext (funext fun i => s2 a b _ (v.2.2 i trivial))
      obtain ⟨f, hf⟩ : ∃ f : (submoduleInProof_336 H Λ J).restrictScalars O →+ (submoduleInProof_336 H Λ J).restrictScalars O, ∀ v, (f v).1 = (algebraMap O A).mapMatrix θ *ᵥ (ρ ∘ v.1) :=
        ⟨AddMonoidHom.mk' (fun v => ⟨_, submoduleMembership_69 ρ s4Impl (mvPolynomialIff (algebraMap O A)).1 v.2⟩) fun a b => Subtype.ext (show _ *ᵥ (ρ ∘ (a.1 + b.1)) = _ *ᵥ (ρ ∘ a.1) + _ *ᵥ (ρ ∘ b.1) by
          rw [← mulVec_add]; exact congrArg _ (funext fun i => map_add ρ _ _)), fun _ => rfl⟩
      obtain ⟨v, hvImpl⟩ := addIdentity_522 f hq z (fun a v => by
          rw [← zero_add (a ^ q • _), ← z _ (t1 a) (f v), ← add_smul, sub_add_cancel]
          refine Subtype.ext ?_
          rw [hf, Submodule.coe_smul, Submodule.coe_smul, hf, ← mulVec_smul]
          exact congrArg _ (funext fun i => by simp [Algebra.smul_def, show ρ (algebraMap O A a) = _ from RingHom.congr_fun s1 a])) ⟨y, y1Impl⟩
      exact ⟨v, v.2, (congrArg Subtype.val hvImpl).trans (hf v)⟩) a3 (idealIff_2.2 (show (residue O).mapMatrix _ = (residue O).mapMatrix _ by
        rw [map_mul, map_mul, map_mul, ← mul_assoc, a2, fr, mul_assoc, mul_eq_one_comm.1 e1, mul_one]))
  exact ⟨r, r1, (mul_assoc _ _ _).trans r2⟩
end PureShimura.ChevalleyGroups
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open PureShimuraBounds.subalgebraInProof_2 (argInProof_2 subgroupInProof Sc subgroupBound existsSubgroupNatAbs existsSubgroupIsUnit existsSubgroupIsUnit_2 existsSubgroupIsUnit_3 existsIsUnitFactorial_6 submoduleMemPow)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
theorem _root_.PureShimuraBounds.subalgebraInProof_2.aevalEqZero_2 : argInProof_2 (subgroupInProof · 3) ForAllDataCharZeroCondition rfl := fun n l H σ _ hR sz =>
  ⟨1, (by have := subgroupBound hR sz; omega : 1 ≤ subgroupInProof _ 3), one_pos, (onePosMvPolynomial_2 n l H σ).choose_spec.2⟩
end PureShimura.ChevalleyGroups
