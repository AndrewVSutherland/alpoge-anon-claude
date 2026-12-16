import Mathlib
import P.TranscendenceValuations.MordellLangCurves.GeneralPosition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open MvPolynomial FunctionFieldHeights
noncomputable section

abbrev ratFuncAlgebraicClosure (V : ValuationSubring AlgebraicClosureCarrier) : Type := IsLocalRing.ResidueField V

open Classical in
def isLocalRingResidue (V : ValuationSubring AlgebraicClosureCarrier) (a : AlgebraicClosureCarrier) : ratFuncAlgebraicClosure V :=
  if h : a ∈ V then IsLocalRing.residue V ⟨a, h⟩ else 0

def mvPolynomialInProof_256 {ι : Type} (V : ValuationSubring AlgebraicClosureCarrier) (P : MvPolynomial ι AlgebraicClosureCarrier) : MvPolynomial ι (ratFuncAlgebraicClosure V) :=
  ∑ m ∈ P.support, monomial m (isLocalRingResidue V (P.coeff m))

def idealMvPolynomial_8 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (V : ValuationSubring AlgebraicClosureCarrier) : Ideal (MvPolynomial S.ι (ratFuncAlgebraicClosure V)) :=
  Ideal.span (mvPolynomialInProof_256 V '' {P | P ∈ S.I ∧ ∀ m, P.coeff m ∈ V})

def mvPolynomialInProof_96 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (V : ValuationSubring AlgebraicClosureCarrier) (i : S.ι) : MvPolynomial S.ι (ratFuncAlgebraicClosure V) := mvPolynomialInProof_256 V (S.F i)

structure ValuationSubringCoefCoeffCoefData (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (V : ValuationSubring AlgebraicClosureCarrier) : Prop where
  coef : ∀ i m, (S.F i).coeff m ∈ V
  prime : (idealMvPolynomial_8 S V).IsPrime
  normal : IsIntegrallyClosed (MvPolynomial S.ι (ratFuncAlgebraicClosure V) ⧸ idealMvPolynomial_8 S V)
  indep : ∀ P : MvPolynomial (Fin S.n) (ratFuncAlgebraicClosure V), rename Sum.inl P ∈ idealMvPolynomial_8 S V → P = 0
  integral : ∀ j, ∃ χ : Polynomial (MvPolynomial (Fin S.n) (ratFuncAlgebraicClosure V)), χ.Monic ∧
    χ.eval₂ (rename Sum.inl : _ →ₐ[ratFuncAlgebraicClosure V] MvPolynomial S.ι (ratFuncAlgebraicClosure V)).toRingHom (X (Sum.inr j)) ∈ idealMvPolynomial_8 S V
  maps : ∀ P ∈ idealMvPolynomial_8 S V, bind₁ (mvPolynomialInProof_96 S V) P ∈ idealMvPolynomial_8 S V
  pole : ∀ (Ω : Type) [Field Ω] [Algebra (ratFuncAlgebraicClosure V) Ω] (y : S.ι → Ω) (O : ValuationSubring Ω), Over (ratFuncAlgebraicClosure V) O →
    idealMvPolynomial_8 S V ≤ colLeSpan (ratFuncAlgebraicClosure V) y →
    max 1 (valueGroupInProof O fun i => aeval y (mvPolynomialInProof_96 S V (.inl i))) = max 1 (valueGroupInProof O fun i => y (.inl i)) ^ S.d

def twoLePrime (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (V : ValuationSubring AlgebraicClosureCarrier) (h : ValuationSubringCoefCoeffCoefData S V) : TwoLeIdealMvPolynomialTrdegData (ratFuncAlgebraicClosure V) where
  n := S.n
  M := S.M
  d := S.d
  two_le := S.two_le
  I := idealMvPolynomial_8 S V
  prime := h.prime
  normal := h.normal
  indep := h.indep
  integral := h.integral
  F := mvPolynomialInProof_96 S V
  maps := h.maps
  pole := h.pole

theorem isAlgClosedInProof_6 (V : ValuationSubring AlgebraicClosureCarrier) : IsAlgClosed (ratFuncAlgebraicClosure V) := by
  open Polynomial in
  refine IsAlgClosed.of_exists_root _ (fun p hpmImpl hirr => ?_)
  obtain ⟨q, hResidueEqMinpoly, hPolynomialIntegral, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.map_surjective (IsLocalRing.residue V) IsLocalRing.residue_surjective p) hpmImpl
  have hdegImpl : (q.map (algebraMap V AlgebraicClosureCarrier)).degree ≠ 0 := by
    rw [hqm.degree_map, hPolynomialIntegral]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root _ hdegImpl
  have hint : IsIntegral V a := ⟨q, hqm, by rw [← Polynomial.eval_map]; exact ha⟩
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := AlgebraicClosureCarrier)).1 hint
  have hy : q.eval y = 0 := by
    have h0 : algebraMap V AlgebraicClosureCarrier (q.eval y) = 0 := by
      rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      exact ha
    exact (map_eq_zero_iff _ (IsFractionRing.injective V AlgebraicClosureCarrier)).1 h0
  refine ⟨IsLocalRing.residue V y, ?_⟩
  rw [← hResidueEqMinpoly, Polynomial.eval_map, Polynomial.eval₂_at_apply, hy, map_zero]

theorem comapLtOne (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (O : ValuationSubring Ω) (p : ℕ)
    (h : O.valuation (p : Ω) < 1) : (O.comap (algebraMap AlgebraicClosureCarrier Ω)).valuation (p : AlgebraicClosureCarrier) < 1 := by
  by_contra hc
  rw [not_lt] at hc
  have hmem : ((p : AlgebraicClosureCarrier)) ∈ O.comap (algebraMap AlgebraicClosureCarrier Ω) := by
    rw [ValuationSubring.mem_comap, map_natCast]
    exact natCast_mem O p
  have h1 : (O.comap (algebraMap AlgebraicClosureCarrier Ω)).valuation (p : AlgebraicClosureCarrier) = 1 :=
    le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 hmem) hc
  have hinv : ((p : AlgebraicClosureCarrier))⁻¹ ∈ O.comap (algebraMap AlgebraicClosureCarrier Ω) := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, h1, inv_one]
  rw [ValuationSubring.mem_comap, map_inv₀, map_natCast, ← ValuationSubring.valuation_le_one_iff,
    map_inv₀] at hinv
  have hp0 : O.valuation (p : Ω) ≠ 0 := by
    intro h0
    rw [h0, inv_zero] at hinv
    have : (p : AlgebraicClosureCarrier) = 0 := by
      rw [← map_eq_zero_iff _ (algebraMap AlgebraicClosureCarrier Ω).injective, map_natCast]
      exact (Valuation.zero_iff _).1 h0
    rw [this, map_zero] at h1
    exact zero_ne_one h1
  have := (inv_le_one₀ (pos_iff_ne_zero.2 hp0)).1 hinv
  exact absurd h (not_lt.2 this)

theorem isLocalRingIdentity_8 (V : ValuationSubring AlgebraicClosureCarrier) (a : V) : isLocalRingResidue V (a : AlgebraicClosureCarrier) = IsLocalRing.residue V a := by
  simp [isLocalRingResidue, a.2]

theorem subtypeEqIsLocalRing_3 {ι : Type} (V : ValuationSubring AlgebraicClosureCarrier) (P : MvPolynomial ι AlgebraicClosureCarrier)
    (hP : ∀ m, P.coeff m ∈ V) :
    ∃ Q : MvPolynomial ι V, map V.subtype Q = P ∧ map (IsLocalRing.residue V) Q = mvPolynomialInProof_256 V P := by
  refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, hP m⟩, ?_, ?_⟩
  · rw [map_sum]
    simp only [map_monomial]
    exact (MvPolynomial.as_sum P).symm
  · rw [map_sum]
    simp only [map_monomial]
    unfold mvPolynomialInProof_256
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← isLocalRingIdentity_8 V ⟨P.coeff m, hP m⟩]

theorem aevalIdentity_706 {ι : Type} (V : ValuationSubring AlgebraicClosureCarrier) (P : MvPolynomial ι AlgebraicClosureCarrier)
    (hP : ∀ m, P.coeff m ∈ V) (w : ι → AlgebraicClosureCarrier) (hw : ∀ i, w i ∈ V) :
    aeval (fun i => isLocalRingResidue V (w i)) (mvPolynomialInProof_256 V P) = isLocalRingResidue V (aeval w P) := by
  obtain ⟨Q, h1, h2⟩ := subtypeEqIsLocalRing_3 V P hP
  set w' : ι → V := fun i => ⟨w i, hw i⟩
  have hw1 : (fun i => isLocalRingResidue V (w i)) = fun i => IsLocalRing.residue V (w' i) := by
    funext i; exact isLocalRingIdentity_8 V (w' i)
  have hw2Impl : w = fun i => V.subtype (w' i) := by funext i; rfl
  rw [← h2, ← h1, hw1, hw2Impl, aeval_def, eval₂_map, aeval_def, eval₂_map]
  have e1 : eval₂ ((algebraMap (ratFuncAlgebraicClosure V) (ratFuncAlgebraicClosure V)).comp (IsLocalRing.residue V))
      (fun i => IsLocalRing.residue V (w' i)) Q = IsLocalRing.residue V (eval w' Q) := by
    rw [eval_eq, eval₂_eq, map_sum]
    simp [map_prod, map_pow]
  have e2 : eval₂ ((algebraMap AlgebraicClosureCarrier AlgebraicClosureCarrier).comp V.subtype) (fun i => V.subtype (w' i)) Q =
      ((eval w' Q : V) : AlgebraicClosureCarrier) := by
    rw [eval_eq, eval₂_eq]
    simp
  rw [e1, e2, isLocalRingIdentity_8]

theorem aevalMvPolynomialGt (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (V : ValuationSubring AlgebraicClosureCarrier) (h : ValuationSubringCoefCoeffCoefData S V) (w : S.ι → AlgebraicClosureCarrier) (hw : ∀ i, w i ∈ V) :
    (twoLePrime S V h).eNNRealIdentity (fun i => isLocalRingResidue V (w i)) = fun i => isLocalRingResidue V (S.eNNRealIdentity w i) := by
  funext j
  show aeval (fun i => isLocalRingResidue V (w i)) (mvPolynomialInProof_96 S V j) = isLocalRingResidue V (aeval w (S.F j))
  exact aevalIdentity_706 V (S.F j) (h.coef j) w hw

theorem vMembership_37 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (V : ValuationSubring AlgebraicClosureCarrier) (h : ValuationSubringCoefCoeffCoefData S V) (w : S.ι → AlgebraicClosureCarrier)
    (hw : ∀ i, w i ∈ V) (i : S.ι) : S.eNNRealIdentity w i ∈ V := by
  show aeval w (S.F i) ∈ V
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine V.toSubring.sum_mem fun m _ => V.toSubring.mul_mem ?_ ?_
  · simpa using h.coef i m
  · exact V.toSubring.prod_mem fun j _ => V.toSubring.pow_mem (hw j) _

theorem powMemV (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (V : ValuationSubring AlgebraicClosureCarrier) (h : ValuationSubringCoefCoeffCoefData S V) (x : S.ι → AlgebraicClosureCarrier) (hx : ∀ i, x i ∈ V) :
    ∀ n i, S.eNNRealIdentity^[n] x i ∈ V := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply']
    exact vMembership_37 S V h _ ih i

theorem isLocalRingIdentity_16 (K : IntermediateField ℚ AlgebraicClosureCarrier) (hK : FiniteDimensional ℚ K)
    (V : ValuationSubring AlgebraicClosureCarrier) (p : ℕ) (hp : p.Prime) (hV : V.valuation (p : AlgebraicClosureCarrier) < 1) :
    {r : ratFuncAlgebraicClosure V | ∃ a : V, (a : AlgebraicClosureCarrier) ∈ K ∧ IsLocalRing.residue V a = r}.Finite := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hpk : ((p : ℕ) : ratFuncAlgebraicClosure V) = 0 := by
    have hm : (p : V) ∈ IsLocalRing.maximalIdeal V := by
      rw [ValuationSubring.valuation_lt_one_iff]; simpa using hV
    rw [← map_natCast (IsLocalRing.residue V)]
    exact (IsLocalRing.residue_eq_zero_iff _).2 hm
  have : CharP (ratFuncAlgebraicClosure V) p := (CharP.charP_iff_prime_eq_zero hp).2 hpk
  let _ : Algebra (ZMod p) (ratFuncAlgebraicClosure V) := ZMod.algebra (ratFuncAlgebraicClosure V) p
  set S0 := {r : ratFuncAlgebraicClosure V | ∃ a : V, (a : AlgebraicClosureCarrier) ∈ K ∧ IsLocalRing.residue V a = r} with hS0
  have key : ∀ t : Finset (ratFuncAlgebraicClosure V), (LinearIndependent (ZMod p) fun i : t => (i : ratFuncAlgebraicClosure V)) →
      (t : Set (ratFuncAlgebraicClosure V)) ⊆ S0 → t.card ≤ Module.finrank ℚ K := by
    intro t ht htsImpl
    have hlift : ∀ i : t, ∃ a : V, (a : AlgebraicClosureCarrier) ∈ K ∧ IsLocalRing.residue V a = i := fun i => htsImpl i.2
    choose a haK completionEqZero using hlift
    let f : t → K := fun i => ⟨a i, haK i⟩
    have hLinearIndependentEqBy_3 : LinearIndependent ℤ f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      by_contra hNeInProof
      push Not at hNeInProof
      obtain ⟨i0, hi0Impl⟩ := hNeInProof
      obtain ⟨h, hgh, hgcd⟩ := Finset.extract_gcd g (Finset.univ_nonempty_iff.2 ⟨i0⟩)
      have hd : Finset.univ.gcd g ≠ 0 := by
        intro hd0Impl; apply hi0Impl; rw [Finset.gcd_eq_zero_iff] at hd0Impl; exact hd0Impl i0 (Finset.mem_univ _)
      have hh : ∑ i, h i • f i = 0 := by
        have h2 : (Finset.univ.gcd g) • ∑ i, h i • f i = 0 := by
          rw [Finset.smul_sum, ← hg]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [hgh i (Finset.mem_univ _), mul_smul]
        exact (smul_eq_zero.1 h2).resolve_left hd
      have hV0 : ∑ i, (h i : V) * a i = 0 := by
        apply Subtype.ext
        have h3 := congrArg (fun z : K => (z : AlgebraicClosureCarrier)) hh
        simpa [f, zsmul_eq_mul] using h3
      have hk : ∑ i, ((h i : ZMod p)) • (i : ratFuncAlgebraicClosure V) = 0 := by
        have h4 := congrArg (IsLocalRing.residue V) hV0
        rw [map_sum, map_zero] at h4
        rw [← h4]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_intCast, completionEqZero i, Algebra.smul_def, map_intCast]
      have hallImpl : ∀ i, (p : ℤ) ∣ h i := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ((Fintype.linearIndependent_iff.1 ht) (fun i => (h i : ZMod p)) hk i)
      have h5 : (p : ℤ) ∣ Finset.univ.gcd h := Finset.dvd_gcd fun i _ => hallImpl i
      rw [hgcd] at h5
      have h6Impl : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (Int.natCast_nonneg p) h5
      exact hp.ne_one (by exact_mod_cast h6Impl)
    have hfQImpl : LinearIndependent ℚ f := (LinearIndependent.iff_fractionRing ℤ ℚ).1 hLinearIndependentEqBy_3
    have h7 := hfQImpl.fintype_card_le_finrank
    simpa using h7
  obtain ⟨b, hbSImpl, hbspanImpl, hElimIdentity_4⟩ := exists_linearIndependent (ZMod p) S0
  have hbfin : b.Finite := by
    by_contra hinf
    obtain ⟨t, htbImpl, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank ℚ K + 1)
    have hLinearIndependentEqSubtype : LinearIndependent (ZMod p) fun i : t => (i : ratFuncAlgebraicClosure V) := hElimIdentity_4.comp (fun i : t => (⟨i.1, htbImpl i.2⟩ : b)) (fun i j hij => by simp only [Subtype.mk.injEq] at hij; exact Subtype.ext hij)
    have := key t hLinearIndependentEqSubtype (htbImpl.trans hbSImpl)
    omega
  have : FiniteDimensional (ZMod p) (Submodule.span (ZMod p) S0) := by
    rw [← hbspanImpl]; exact FiniteDimensional.span_of_finite (ZMod p) hbfin
  have : Finite (Submodule.span (ZMod p) S0) := Module.finite_of_finite (ZMod p)
  exact (Set.toFinite ((Submodule.span (ZMod p) S0 : Set (ratFuncAlgebraicClosure V)))).subset Submodule.subset_span

theorem powIdentity_604 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (x : S.ι → AlgebraicClosureCarrier) (V : ValuationSubring AlgebraicClosureCarrier) (p : ℕ) (hp : p.Prime)
    (hV : V.valuation (p : AlgebraicClosureCarrier) < 1) : {u : S.ι → ratFuncAlgebraicClosure V | ∃ n, u = fun i => isLocalRingResidue V (S.eNNRealIdentity^[n] x i)}.Finite := by
  classical
  set G : Set AlgebraicClosureCarrier := Set.range x ∪ ⋃ i, (fun m => (S.F i).coeff m) '' ((S.F i).support : Set _) with hG
  have hGf : G.Finite :=
    (Set.finite_range x).union (Set.finite_iUnion fun i => (Finset.finite_toSet _).image _)
  have : Finite G := hGf.to_subtype
  have hK : FiniteDimensional ℚ (IntermediateField.adjoin ℚ G) :=
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  have hcoefImpl : ∀ i m, (S.F i).coeff m ∈ IntermediateField.adjoin ℚ G := by
    intro i m
    by_cases hm : m ∈ (S.F i).support
    · exact IntermediateField.subset_adjoin _ _ (Or.inr (Set.mem_iUnion.2 ⟨i, m, hm, rfl⟩))
    · rw [MvPolynomial.notMem_support_iff.1 hm]; exact zero_mem _
  have hColMembership : ∀ n i, S.eNNRealIdentity^[n] x i ∈ IntermediateField.adjoin ℚ G := by
    intro n
    induction n with
    | zero => intro i; exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply']
      simp only [TwoLeIdealMvPolynomialTrdegData.eNNRealIdentity]
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
      exact sum_mem fun m _ => mul_mem (by simpa using hcoefImpl i m) (prod_mem fun j _ => pow_mem (ih j) _)
  have hT := (isLocalRingIdentity_16 (IntermediateField.adjoin ℚ G) hK V p hp hV).insert 0
  refine (Set.Finite.pi (t := fun _ : S.ι => insert (0 : ratFuncAlgebraicClosure V)
    {r : ratFuncAlgebraicClosure V | ∃ a : V, (a : AlgebraicClosureCarrier) ∈ IntermediateField.adjoin ℚ G ∧ IsLocalRing.residue V a = r})
    fun _ => hT).subset ?_
  rintro u ⟨n, rfl⟩
  rw [Set.mem_univ_pi]
  intro i
  simp only [isLocalRingResidue]
  split_ifs with h
  · exact Or.inr ⟨⟨_, h⟩, hColMembership n i, rfl⟩
  · exact Or.inl rfl

theorem comapIdentity_48 (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (O : ValuationSubring Ω) (a c : AlgebraicClosureCarrier)
    (ha : a ∈ O.comap (algebraMap AlgebraicClosureCarrier Ω)) (hc : c ∈ O.comap (algebraMap AlgebraicClosureCarrier Ω))
    (h : O.valuation (algebraMap AlgebraicClosureCarrier Ω a - algebraMap AlgebraicClosureCarrier Ω c) < 1) :
    isLocalRingResidue (O.comap (algebraMap AlgebraicClosureCarrier Ω)) a = isLocalRingResidue (O.comap (algebraMap AlgebraicClosureCarrier Ω)) c := by
  unfold isLocalRingResidue
  simp only [ha, hc, ↓reduceDIte]
  apply (Ideal.Quotient.eq).2
  by_contra hn
  have hu : IsUnit ((⟨a, ha⟩ : O.comap (algebraMap AlgebraicClosureCarrier Ω)) - ⟨c, hc⟩) := by
    rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hn
  obtain ⟨u, hu⟩ := hu
  have hvalImpl : ((u : O.comap (algebraMap AlgebraicClosureCarrier Ω)) : AlgebraicClosureCarrier) = a - c := by rw [hu]; rfl
  have hinv : ((u : O.comap (algebraMap AlgebraicClosureCarrier Ω)) : AlgebraicClosureCarrier) * (((u⁻¹ : (O.comap (algebraMap AlgebraicClosureCarrier Ω))ˣ) :
      O.comap (algebraMap AlgebraicClosureCarrier Ω)) : AlgebraicClosureCarrier) = 1 := by
    have := congrArg Subtype.val u.mul_inv
    exact this
  have hmem : algebraMap AlgebraicClosureCarrier Ω (((u⁻¹ : (O.comap (algebraMap AlgebraicClosureCarrier Ω))ˣ) : O.comap (algebraMap AlgebraicClosureCarrier Ω)) : AlgebraicClosureCarrier) ∈ O :=
    ValuationSubring.mem_comap.1 (((u⁻¹ : (O.comap (algebraMap AlgebraicClosureCarrier Ω))ˣ) : O.comap (algebraMap AlgebraicClosureCarrier Ω)).2)
  have hle := (ValuationSubring.valuation_le_one_iff O _).2 hmem
  have h1 := congrArg (fun z => O.valuation (algebraMap AlgebraicClosureCarrier Ω z)) hinv
  simp only [map_mul, map_one, hvalImpl, map_sub] at h1
  have : O.valuation (algebraMap AlgebraicClosureCarrier Ω a - algebraMap AlgebraicClosureCarrier Ω c) *
      O.valuation (algebraMap AlgebraicClosureCarrier Ω (((u⁻¹ : (O.comap (algebraMap AlgebraicClosureCarrier Ω))ˣ) : O.comap (algebraMap AlgebraicClosureCarrier Ω)) : AlgebraicClosureCarrier))
      < 1 :=
    lt_of_le_of_lt (by
      calc _ ≤ O.valuation (algebraMap AlgebraicClosureCarrier Ω a - algebraMap AlgebraicClosureCarrier Ω c) * 1 := by gcongr
        _ = _ := mul_one _) h
  rw [h1] at this
  exact lt_irrefl _ this

theorem valuationLtOne_162 (ι : Type) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (O : ValuationSubring Ω)
    (P : MvPolynomial ι AlgebraicClosureCarrier) (hP : ∀ m, P.coeff m ∈ O.comap (algebraMap AlgebraicClosureCarrier Ω)) (u v : ι → Ω)
    (hu : ∀ i, u i ∈ O) (hvImpl : ∀ i, v i ∈ O) (huv : ∀ i, O.valuation (u i - v i) < 1) :
    O.valuation (aeval u P - aeval v P) < 1 := by
  obtain ⟨Q, rfl⟩ : P ∈ Set.range (MvPolynomial.map (O.comap (algebraMap AlgebraicClosureCarrier Ω)).subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨m, _, rfl⟩ := mem_coeffs_iff.1 hx
    exact ⟨⟨_, hP m⟩, rfl⟩
  let g : O.comap (algebraMap AlgebraicClosureCarrier Ω) →+* O :=
    ((algebraMap AlgebraicClosureCarrier Ω).comp (O.comap (algebraMap AlgebraicClosureCarrier Ω)).subtype).codRestrict O (fun x => x.2)
  have key : ∀ (w : ι → Ω) (w' : ι → O), (∀ i, (w' i : Ω) = w i) →
      aeval w (MvPolynomial.map (O.comap (algebraMap AlgebraicClosureCarrier Ω)).subtype Q) = ((eval₂ g w' Q : O) : Ω) := by
    intro w w' hw
    have e1 : ((eval₂ g w' Q : O) : Ω) = eval₂ (O.subtype.comp g) (O.subtype ∘ w') Q :=
      eval₂_comp_left O.subtype g w' Q
    rw [e1, aeval_def, eval₂_map]
    congr 1
    funext i
    exact (hw i).symm
  rw [key u (fun i => ⟨u i, hu i⟩) (fun _ => rfl), key v (fun i => ⟨v i, hvImpl i⟩) (fun _ => rfl)]
  show O.valuation ((eval₂ g (fun i => ⟨u i, hu i⟩) Q - eval₂ g (fun i => ⟨v i, hvImpl i⟩) Q : O) : Ω) < 1
  rw [← ValuationSubring.valuation_lt_one_iff, ← Ideal.Quotient.eq, eval₂_comp_left, eval₂_comp_left]
  congr 1
  funext i
  exact Ideal.Quotient.eq.2 ((ValuationSubring.valuation_lt_one_iff O _).2 (huv i))

theorem comapIdentity_45 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (O : ValuationSubring Ω)
    (h : ValuationSubringCoefCoeffCoefData S (O.comap (algebraMap AlgebraicClosureCarrier Ω))) (y : ℤ → S.ι → Ω) (w : ℤ → S.ι → AlgebraicClosureCarrier)
    (hy : ∀ b, S.eNNRealIdentity (y (b + 1)) = y b)
    (hw : ∀ b i, w b i ∈ O.comap (algebraMap AlgebraicClosureCarrier Ω) ∧ O.valuation (y b i - algebraMap AlgebraicClosureCarrier Ω (w b i)) < 1) (b : ℤ) :
    (fun i => isLocalRingResidue (O.comap (algebraMap AlgebraicClosureCarrier Ω)) (S.eNNRealIdentity (w (b + 1)) i)) =
      fun i => isLocalRingResidue (O.comap (algebraMap AlgebraicClosureCarrier Ω)) (w b i) := by
  funext i
  have hyO : ∀ c j, y c j ∈ O := fun c j => by
    have h1 := (hw c j).2
    have h2 := ValuationSubring.mem_comap.1 (hw c j).1
    have e : y c j = (y c j - algebraMap AlgebraicClosureCarrier Ω (w c j)) + algebraMap AlgebraicClosureCarrier Ω (w c j) := by ring
    rw [e]
    exact O.add_mem _ _ ((ValuationSubring.valuation_le_one_iff O _).1 (le_of_lt h1)) h2
  have happ : ∀ c j, S.eNNRealIdentity (w c) j = aeval (w c) (S.F j) := fun _ _ => rfl
  apply comapIdentity_48 Ω O
  · rw [happ]
    show eval (w (b + 1)) (S.F i) ∈ _
    exact eval_mem (fun m _ => h.coef i m) (fun j => (hw (b + 1) j).1)
  · exact (hw b i).1
  · have e1 : algebraMap AlgebraicClosureCarrier Ω (S.eNNRealIdentity (w (b + 1)) i) =
        aeval (fun j => algebraMap AlgebraicClosureCarrier Ω (w (b + 1) j)) (S.F i) := by
      rw [happ]
      exact (aeval_algebraMap_apply Ω (w (b + 1)) (S.F i)).symm
    have e2 : y b i = aeval (y (b + 1)) (S.F i) := by rw [← hy b]; rfl
    have e3Impl : algebraMap AlgebraicClosureCarrier Ω (S.eNNRealIdentity (w (b + 1)) i) - algebraMap AlgebraicClosureCarrier Ω (w b i) =
        (aeval (fun j => algebraMap AlgebraicClosureCarrier Ω (w (b + 1) j)) (S.F i) - aeval (y (b + 1)) (S.F i)) +
          (y b i - algebraMap AlgebraicClosureCarrier Ω (w b i)) := by
      rw [e1, ← e2]; ring
    rw [e3Impl]
    apply Valuation.map_add_lt _ _ (hw b i).2
    apply valuationLtOne_162 _ Ω O (S.F i) (fun m => h.coef i m)
    · exact fun j => ValuationSubring.mem_comap.1 (hw (b + 1) j).1
    · exact hyO (b + 1)
    · intro j
      rw [Valuation.map_sub_swap]
      exact (hw (b + 1) j).2

theorem powIdentity_917 {α : Type} (f : α → α) (z : ℤ → α) (h : ∀ b, f (z (b + 1)) = z b)
    (b : ℤ) (k : ℕ) : f^[k] (z (b + k)) = z b := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, show b + ((k + 1 : ℕ) : ℤ) = (b + k) + 1 by push_cast; ring, h, ih]

theorem addIdentity_708 {α : Type} (f : α → α) (z : ℤ → α) (T : Set α) (hT : T.Finite) (hz : ∀ b, z b ∈ T)
    (h : ∀ b, f (z (b + 1)) = z b) : ∃ π : ℕ, 0 < π ∧ ∀ b, z (b + π) = z b := by
  classical
  set n := hT.toFinset.card with hn
  refine ⟨n.factorial, Nat.factorial_pos _, fun b => ?_⟩
  have key : ∀ i j : ℕ, i < j → j ≤ n →
      z (b + n.factorial + i) = z (b + n.factorial + j) → z (b + n.factorial) = z b := by
    intro i j hij hjn he
    set y := z (b + n.factorial + i) with hy
    have hp : f^[j - i] y = y := by
      have h1 := powIdentity_917 f z h (b + n.factorial + i) (j - i)
      rw [show b + (n.factorial : ℤ) + i + ((j - i : ℕ) : ℤ) = b + n.factorial + j by
        push_cast [hij.le]; ring, ← he] at h1
      exact h1
    have hper : Function.IsPeriodicPt f (j - i) y := hp
    have hdvd : j - i ∣ n.factorial := Nat.dvd_factorial (by omega) (by omega)
    obtain ⟨m, hm⟩ := hdvd
    have hfix : f^[n.factorial] y = y := by
      rw [hm]; exact (hper.mul_const m).eq
    have e1 := powIdentity_917 f z h (b + n.factorial) i
    have e2 := powIdentity_917 f z h b (i + n.factorial)
    rw [show b + ((i + n.factorial : ℕ) : ℤ) = b + n.factorial + i by push_cast; ring,
      Function.iterate_add_apply, ← hy, hfix] at e2
    rw [← e1, ← e2]
  have hmaps : ∀ j ∈ Finset.range (n + 1), z (b + n.factorial + j) ∈ hT.toFinset :=
    fun j _ => by simpa using hz _
  obtain ⟨i, hi, j, hj, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp [hn]) hmaps
  simp only [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt (by omega) heq
  · exact key j i hlt (by omega) heq.symm

end
end ValuationHeightToolkit
