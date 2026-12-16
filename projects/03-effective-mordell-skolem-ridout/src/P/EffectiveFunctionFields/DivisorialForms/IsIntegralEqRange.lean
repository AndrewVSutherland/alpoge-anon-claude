module
public import P.EffectiveFunctionFields.DivisorialForms.Subfield
public import P.ThetaIntegralModels.KrullDimension.ArithmeticAbelianHeights

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Arithmetic.CharZeroOpensCondition Fintype
open scoped Nat

variable {g M : ℕ}

private theorem subalgebraOpens_38 (d : ℕ) : SubalgebraOpensAlgebraMapCondition d (0 : FractionRingSubalgebraOpensCarrier g) := by
  simpa using algebraMapSubalgebraOpens_3 (g := g) (subalgebraOpens_10 d)

private theorem arithmeticAbelianHeights_257 : SubalgebraOpensAlgebraMapCondition 0 (1 : FractionRingSubalgebraOpensCarrier g) := by
  simpa using algebraMapSubalgebraOpens_3 (g := g) (algebraMapSubalgebraOpens_2 (g := g) 1)

private theorem SubalgebraOpensAlgebraMapCondition.algebraMapInProof_133 {d : ℕ} (q : ℚ) {x : FractionRingSubalgebraOpensCarrier g}
    (hx : SubalgebraOpensAlgebraMapCondition d x) : SubalgebraOpensAlgebraMapCondition d (algebraMap ℚ (FractionRingSubalgebraOpensCarrier g) q * x) := by
  have hq : algebraMap ℚ (FractionRingSubalgebraOpensCarrier g) q = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)
      (algebraMap ℂ (subalgebraOpens g) (algebraMap ℚ ℂ q)) :=
    congrArg (fun f : ℚ →+* FractionRingSubalgebraOpensCarrier g => f q) (RingHom.ext_rat _
      ((algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)).comp ((algebraMap ℂ (subalgebraOpens g)).comp (algebraMap ℚ ℂ))))
  have h := (algebraMapSubalgebraOpens_3 (algebraMapSubalgebraOpens_2 (g := g) (algebraMap ℚ ℂ q))).mul hx
  rwa [zero_add, ← hq] at h

private theorem SubalgebraOpensAlgebraMapCondition.zeroMulPowZero_2 {w : ℕ} {x : FractionRingSubalgebraOpensCarrier g} (hx : SubalgebraOpensAlgebraMapCondition w x)
    (n : ℕ) : SubalgebraOpensAlgebraMapCondition (n * w) (x ^ n) := by
  induction n with
  | zero =>
    rw [zero_mul, pow_zero]
    exact arithmeticAbelianHeights_257
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hx

private theorem SubalgebraOpensAlgebraMapCondition.sumMemDeg {ι : Type*} (t : Finset ι) (deg : ι → ℕ)
    (x : ι → FractionRingSubalgebraOpensCarrier g) (hx : ∀ i ∈ t, SubalgebraOpensAlgebraMapCondition (deg i) (x i)) :
    SubalgebraOpensAlgebraMapCondition (∑ i ∈ t, deg i) (∏ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact arithmeticAbelianHeights_257
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).mul (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem SubalgebraOpensAlgebraMapCondition.sumMembership_85 {ι : Type*} (t : Finset ι) {d : ℕ} (x : ι → FractionRingSubalgebraOpensCarrier g)
    (hx : ∀ i ∈ t, SubalgebraOpensAlgebraMapCondition d (x i)) : SubalgebraOpensAlgebraMapCondition d (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact subalgebraOpens_38 d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).add (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem aevalInProof_74 {σ : Type*} {w : σ → ℕ} {x : σ → FractionRingSubalgebraOpensCarrier g}
    (hx : ∀ s, SubalgebraOpensAlgebraMapCondition (w s) (x s)) {G : MvPolynomial σ ℚ} {d : ℕ}
    (hG : G.IsWeightedHomogeneous w d) : SubalgebraOpensAlgebraMapCondition d (aeval x G) := by
  classical
  rw [aeval_def, eval₂_eq]
  refine SubalgebraOpensAlgebraMapCondition.sumMembership_85 _ _ fun m hm => ?_
  refine SubalgebraOpensAlgebraMapCondition.algebraMapInProof_133 _ ?_
  rw [← hG (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
  exact SubalgebraOpensAlgebraMapCondition.sumMemDeg _ (fun i => m i • w i) (fun i => x i ^ m i) fun i _ => by
    rw [smul_eq_mul]
    exact SubalgebraOpensAlgebraMapCondition.zeroMulPowZero_2 (hx i) (m i)

private theorem SubalgebraOpensAlgebraMapCondition.hQHP {m d : ℕ} {a b : FractionRingSubalgebraOpensCarrier g}
    (ha : SubalgebraOpensAlgebraMapCondition m a) (hb : SubalgebraOpensAlgebraMapCondition d b) (hb0Impl : b ≠ 0) (hdm : d ≤ m) :
    SubalgebraOpensAlgebraMapCondition (m - d) (a / b) := by
  obtain ⟨e₁, P, Q, hQ, hP, hQf, hae⟩ := ha
  obtain ⟨e₂, P', Q', hQ', hP', hHQHP, hbe⟩ := hb
  have hinj := IsFractionRing.injective (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)
  have hPolynomialDistinct : P' ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_eq_zero] at hbe
    exact hbe.elim hb0Impl ((map_ne_zero_iff _ hinj).mpr hQ')
  refine ⟨e₁ + (d + e₂), P * Q', Q * P', mul_ne_zero hQ hPolynomialDistinct, ?_, hQf.mul hP', ?_⟩
  · convert hP.mul hHQHP using 1
    omega
  · rw [map_mul, map_mul, ← hae, ← hbe]
    field_simp

private theorem frameInProof_68
    (o : Option (CharZeroDerivationRankGermData g M ⊕ Frame g M ⊕ (Fin g → CharZeroDerivationRankGermData g M))) :
    SubalgebraOpensAlgebraMapCondition (frameInProof_41 g M o) (frameInProof_32 g M o) := by
  rcases o with _ | a | f | E
  · exact algebraMapSubalgebraOpens_3 (algebraMapSubalgebraOpens_2 _)
  · exact algebraMapSubalgebraOpens_3 (expInProof_23 M a)
  · exact algebraMapSubalgebraOpens_3 (subalgebraOpens_18 M f)
  · exact algebraMapSubalgebraOpens_3 (subalgebraOpens_16 M E)

private theorem supportEqP_2 {σ : Type*} (w : σ → ℕ)
    (P : MvPolynomial σ ℚ) :
    ∑ m ∈ P.support.image (Finsupp.weight w), weightedHomogeneousComponent w m P = P := by
  classical
  conv_rhs => rw [← sum_weightedHomogeneousComponent w P]
  refine (finsum_eq_sum_of_support_subset _ fun m hm => ?_).symm
  by_contra h
  refine hm (weightedHomogeneousComponent_eq_zero' m P fun d hd hdm => h ?_)
  exact Finset.mem_image.2 ⟨d, hd, hdm⟩

private theorem weightedHomogeneousComponentRing {P : MvPolynomial
    (Option (CharZeroDerivationRankGermData g M ⊕ Frame g M ⊕ (Fin g → CharZeroDerivationRankGermData g M))) ℚ}
    (hP : P ∈ RingHom.ker (aeval (R := ℚ) (frameInProof_32 g M))) (m : ℕ) :
    weightedHomogeneousComponent (frameInProof_41 g M) m P ∈ RingHom.ker (aeval (R := ℚ) (frameInProof_32 g M)) := by
  classical
  rw [RingHom.mem_ker] at hP ⊢
  have hsum : ∑ k ∈ P.support.image (Finsupp.weight (frameInProof_41 g M)),
      aeval (frameInProof_32 g M) (weightedHomogeneousComponent (frameInProof_41 g M) k P) = 0 := by
    rw [← map_sum, supportEqP_2, hP]
  by_cases hm : m ∈ P.support.image (Finsupp.weight (frameInProof_41 g M))
  · exact SubalgebraOpensAlgebraMapCondition.valueEqZero_56 (fun k _ => aevalInProof_74
      frameInProof_68 (weightedHomogeneousComponent_isWeightedHomogeneous k P)) hsum m hm
  · rw [weightedHomogeneousComponent_eq_zero' m P fun d hd hdm => hm (Finset.mem_image.2 ⟨d, hd, hdm⟩),
      map_zero]

private theorem weightedHomogeneousComponentEqZero_3 {σ : Type*} {w : σ → ℕ}
    (P : MvPolynomial σ ℚ) {H : MvPolynomial σ ℚ} {D k : ℕ} (hH : H.IsWeightedHomogeneous w D)
    (hk : k < D) : weightedHomogeneousComponent w k (P * H) = 0 := by
  classical
  ext μ
  rw [coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  split_ifs with hμ
  · rw [coeff_mul]
    refine Finset.sum_eq_zero fun differentiableOnIdentity hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases hb : H.coeff differentiableOnIdentity.2 = 0
    · rw [hb, mul_zero]
    · have h1 := hH hb
      have h2 : Finsupp.weight w μ = Finsupp.weight w differentiableOnIdentity.1 + Finsupp.weight w differentiableOnIdentity.2 := by
        rw [← hab, map_add]
      omega
  · rfl

private theorem sMembership_51 {σ : Type} {w : σ → ℕ} {𝔭 : Ideal (MvPolynomial σ ℚ)}
    [𝔭.IsPrime] (hWeightedHomogeneousComponent : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    {s H : MvPolynomial σ ℚ} {m d : ℕ} (hs : s.IsWeightedHomogeneous w m)
    (hH : H.IsWeightedHomogeneous w d) (hH0 : H ∉ 𝔭) (hmdImpl : m < d)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭)
      (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 s) /
        algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 H))) :
    s ∈ 𝔭 := by
  classical
  obtain ⟨p, hp, hpe⟩ := hint
  have hinj := IsFractionRing.injective (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
  have hHImpl : algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 H) ≠ 0 := by
    rw [map_ne_zero_iff _ hinj, Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact hH0
  have h2 := Polynomial.scaleRoots_eval₂_mul (p := p)
    (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))) (algebraMap _ _ (Ideal.Quotient.mk 𝔭 s) /
      algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 H)) (Ideal.Quotient.mk 𝔭 H)
  rw [mul_div_cancel₀ _ hHImpl, hpe, mul_zero, Polynomial.eval₂_at_apply, map_eq_zero_iff _ hinj,
    Polynomial.eval_eq_sum_range, Polynomial.natDegree_scaleRoots, Finset.sum_range_succ,
    Polynomial.coeff_scaleRoots, Nat.sub_self, pow_zero, mul_one, hp.coeff_natDegree, one_mul] at h2
  choose Q hQ using fun i => Ideal.Quotient.mk_surjective (I := 𝔭) (p.coeff i)
  have hmem : ∑ i ∈ Finset.range p.natDegree, Q i * (H ^ (p.natDegree - i) * s ^ i) +
      s ^ p.natDegree ∈ 𝔭 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_sum, map_pow, ← h2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_scaleRoots, map_mul, map_mul, map_pow, map_pow, hQ, mul_assoc]
  have hsn : (s ^ p.natDegree).IsWeightedHomogeneous w (p.natDegree * m) := by
    simpa using hs.pow p.natDegree
  have hc := hWeightedHomogeneousComponent _ hmem (p.natDegree * m)
  rw [map_add, map_sum, Finset.sum_eq_zero fun i hi => ?_, zero_add,
    hsn.weightedHomogeneousComponent_same] at hc
  · exact ‹𝔭.IsPrime›.mem_of_pow_mem _ hc
  · rw [Finset.mem_range] at hi
    refine weightedHomogeneousComponentEqZero_3 _ ((hH.pow _).mul (hs.pow _)) ?_
    have h3 : (p.natDegree - i) * m < (p.natDegree - i) * d :=
      Nat.mul_lt_mul_of_pos_left hmdImpl (Nat.sub_pos_of_lt hi)
    have h4 : p.natDegree * m = (p.natDegree - i) * m + i * m := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hi.le]
    rw [smul_eq_mul, smul_eq_mul]
    omega

private theorem aevalMembership_45 (P : MvPolynomial
    (Option (CharZeroDerivationRankGermData g M ⊕ Frame g M ⊕ (Fin g → CharZeroDerivationRankGermData g M))) ℚ) :
    aeval (frameInProof_32 g M) P ∈ subfieldInProof_36 g M := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    rw [aeval_C, eq_ratCast]
    exact SubfieldClass.ratCast_mem _ q
  | add P Q hP hQ =>
    rw [map_add]
    exact add_mem hP hQ
  | mul_X P o hP =>
    rw [map_mul, aeval_X]
    exact mul_mem hP (Subfield.subset_closure ⟨o, rfl⟩)

theorem isIntegralEqRange {x : FractionRingSubalgebraOpensCarrier g} (hx : x ∈ subfieldInProof_36 g M)
    (hint : IsIntegral (subalgebraInProof_65 g M) x) : ∃ (D : ℕ) (xs : ℕ → FractionRingSubalgebraOpensCarrier g),
    (∀ d, SubalgebraOpensAlgebraMapCondition d (xs d) ∧ xs d ∈ subfieldInProof_36 g M ∧ IsIntegral (subalgebraInProof_65 g M) (xs d)) ∧
      x = ∑ d ∈ Finset.range D, xs d := by
  classical
  set ev : MvPolynomial (Option (CharZeroDerivationRankGermData g M ⊕ Frame g M ⊕ (Fin g → CharZeroDerivationRankGermData g M))) ℚ →ₐ[ℚ]
    FractionRingSubalgebraOpensCarrier g := aeval (frameInProof_32 g M) with logHeightLeFinrank
  have : (RingHom.ker ev).IsPrime := RingHom.ker_isPrime ev
  have hκ : Function.Injective (Ideal.kerLiftAlg ev) := Ideal.kerLiftAlg_injective ev
  let ψ : FractionRing (MvPolynomial (Option (CharZeroDerivationRankGermData g M ⊕ Frame g M ⊕ (Fin g → CharZeroDerivationRankGermData g M))) ℚ ⧸
      RingHom.ker ev) →+* FractionRingSubalgebraOpensCarrier g := IsFractionRing.lift hκ
  have hψ : ∀ a, ψ (algebraMap _ _ a) = (Ideal.kerLiftAlg ev) a := IsFractionRing.lift_algebraMap hκ
  have hAlgebraMapIdentity_87 : ∀ P, ψ (algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker ev) P)) = ev P := fun P =>
    (hψ _).trans (Ideal.kerLiftAlg_mk ev P)
  have hA : ∀ P, ev P ∈ subalgebraInProof_65 g M := fun P => by
    rw [subalgebraInProof_65, Algebra.adjoin_range_eq_range_aeval, logHeightLeFinrank]
    exact ⟨P, rfl⟩
  have hIdealIdentity_9 : ∀ a, (Ideal.kerLiftAlg ev) a ∈ subalgebraInProof_65 g M := fun a => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.kerLiftAlg_mk ev]
    exact hA P
  let e₀ := (Ideal.kerLiftAlg ev).codRestrict (subalgebraInProof_65 g M) hIdealIdentity_9
  have he₀ : Function.Bijective e₀ := by
    refine ⟨fun a b hab => hκ (congrArg Subtype.val hab), fun a => ?_⟩
    have ha : (a : FractionRingSubalgebraOpensCarrier g) ∈ ev.range := by
      rw [logHeightLeFinrank, ← Algebra.adjoin_range_eq_range_aeval]
      exact a.2
    obtain ⟨P, hP⟩ := ha
    exact ⟨Ideal.Quotient.mk _ P, Subtype.ext hP⟩
  let e := RingEquiv.ofBijective e₀ he₀
  have he : ∀ a, ((e a : subalgebraInProof_65 g M) : FractionRingSubalgebraOpensCarrier g) = (Ideal.kerLiftAlg ev) a := fun _ => rfl
  have hrange : subfieldInProof_36 g M ≤ ψ.fieldRange := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨o, rfl⟩
    exact ⟨_, (hAlgebraMapIdentity_87 (X o)).trans (aeval_X _ o)⟩
  obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.mp (hrange hx)
  have hcomp : (algebraMap (subalgebraInProof_65 g M) (FractionRingSubalgebraOpensCarrier g)).comp e.toRingHom =
      ψ.comp (algebraMap _ _) := RingHom.ext fun a => (he a).trans (hψ a).symm
  have hy : IsIntegral (MvPolynomial (Option (CharZeroDerivationRankGermData g M ⊕ Frame g M ⊕ (Fin g → CharZeroDerivationRankGermData g M))) ℚ ⧸
      RingHom.ker ev) y := by
    obtain ⟨p, hp, hpe⟩ := hint
    refine ⟨p.map (e.symm : subalgebraInProof_65 g M →+* _), hp.map _, ψ.injective ?_⟩
    rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    convert hpe using 2
    ext a
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, hψ]
    rw [← he, e.apply_symm_apply]
    rfl
  obtain ⟨H, d, hH, hH0, T, s, hs, hyeq, hValuationIdentity_12⟩ :=
    Arithmetic.AbelianHeights.SubringCarrier.finiteTypeMvPolynomial Arithmetic.AbelianHeights.SubringCarrier.arithmeticAbelianHeights_218
      Arithmetic.AbelianHeights.SubringCarrier.submoduleQuotient _ (frameInProof_41 g M) (RingHom.ker ev)
      (fun P hP m => weightedHomogeneousComponentRing hP m) y hy
  have hRingHomDistinct : ev H ≠ 0 := fun h0 => hH0 (RingHom.mem_ker.mpr h0)
  have hAlgebraMapIdeal : ∀ m, ψ (algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker ev) (s m)) /
      algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker ev) H)) = ev (s m) / ev H := fun m => by
    rw [map_div₀, hAlgebraMapIdentity_87, hAlgebraMapIdentity_87]
  have hIntegrableEqBy : ∀ m ∈ T, IsIntegral (subalgebraInProof_65 g M) (ev (s m) / ev H) := fun m hm => by
    rw [← hAlgebraMapIdeal]
    exact (hValuationIdentity_12 m hm).map_of_comp_eq _ ψ hcomp
  have hKerLiftAlg : ∀ m ∈ T, m < d → ev (s m) / ev H = 0 := fun m hm hmdImpl => by
    rw [RingHom.mem_ker.mp (sMembership_51
      (fun P hP k => weightedHomogeneousComponentRing hP k) (hs m) hH hH0 hmdImpl (hValuationIdentity_12 m hm)),
      zero_div]
  have coreInProof_96 : ∀ m, d ≤ m → SubalgebraOpensAlgebraMapCondition (m - d) (ev (s m) / ev H) := fun m hdm =>
    SubalgebraOpensAlgebraMapCondition.hQHP (aevalInProof_74 frameInProof_68 (hs m))
      (aevalInProof_74 frameInProof_68 hH) hRingHomDistinct hdm
  have hSubmoduleDepIdentity : ∀ m, ev (s m) / ev H ∈ subfieldInProof_36 g M := fun m =>
    div_mem (aevalMembership_45 _) (aevalMembership_45 _)
  refine ⟨T.sup id + 1, fun k => if k + d ∈ T then ev (s (k + d)) / ev H else 0, fun k => ?_, ?_⟩
  · dsimp only
    split_ifs with hk
    · refine ⟨?_, hSubmoduleDepIdentity _, hIntegrableEqBy _ hk⟩
      simpa using coreInProof_96 (k + d) (Nat.le_add_left d k)
    · exact ⟨subalgebraOpens_38 k, zero_mem _, isIntegral_zero⟩
  · rw [hyeq, map_sum, Finset.sum_congr rfl fun m _ => hAlgebraMapIdeal m]
    symm
    refine Finset.sum_bij_ne_zero (fun k _ _ => k + d) (fun k _ hk => ?_) (fun a _ _ b _ _ hab => by omega)
      (fun m hm hm0 => ?_) (fun k _ hk => ?_)
    · by_contra hkT
      exact hk (ite_eq_right hkT)
    · have hdm : d ≤ m := by
        by_contra hlt
        exact hm0 (hKerLiftAlg m hm (by omega))
      refine ⟨m - d, Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le m d).trans
        (Finset.le_sup (f := id) hm))), ?_, by omega⟩
      rwa [Nat.sub_add_cancel hdm, ite_eq_left hm]
    · have hkT : k + d ∈ T := by
        by_contra hkT
        exact hk (ite_eq_right hkT)
      exact ite_eq_left hkT

end Arithmetic.AbelianHeights.SizedThetaPresentations
