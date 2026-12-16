import Mathlib
import P.IntegralShimuraModels.IntegralExpansions.MvPowerSeriesValuation

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralExpansions
open Matrix PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof

theorem mvPolynomialIdentity_546 {σ X Y : Type} [CommRing X] [CommRing Y] (g : X →+* Y) (x : σ → X)
    (P : MvPolynomial σ ℤ) : g (MvPolynomial.aeval x P) = MvPolynomial.aeval (g ∘ x) P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left,
    Subsingleton.elim (g.comp (algebraMap ℤ X)) (algebraMap ℤ Y)]

theorem polynomialIdentity_146 {X Y : Type} [CommRing X] [CommRing Y] (g : X →+* Y) (x : X)
    (P : Polynomial ℤ) : g (Polynomial.aeval x P) = Polynomial.aeval (g x) P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
    Subsingleton.elim (g.comp (algebraMap ℤ X)) (algebraMap ℤ Y)]

theorem mvPolynomialIdentity_504 {σ B : Type} [CommRing B] (p : ℕ) [Algebra (ZMod p) B] (v : σ → B)
    (P : MvPolynomial σ ℤ) :
    MvPolynomial.aeval v (MvPolynomial.map (Int.castRingHom (ZMod p)) P) = MvPolynomial.aeval v P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
    Subsingleton.elim ((algebraMap (ZMod p) B).comp (Int.castRingHom (ZMod p))) (algebraMap ℤ B)]

theorem polynomialIdentity_140 {B : Type} [CommRing B] (p : ℕ) [Algebra (ZMod p) B] (v : B)
    (P : Polynomial ℤ) :
    Polynomial.aeval v (Polynomial.map (Int.castRingHom (ZMod p)) P) = Polynomial.aeval v P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map,
    Subsingleton.elim ((algebraMap (ZMod p) B).comp (Int.castRingHom (ZMod p))) (algebraMap ℤ B)]

theorem isAlgebraicZMod_5 {B : Type} [CommRing B] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B] (c : B)
    (P : Polynomial ℤ) (hP : Polynomial.aeval c P = 0) (hc : ∃ n, ¬ (p : ℤ) ∣ P.coeff n) :
    IsAlgebraic (ZMod p) c := by
  refine ⟨P.map (Int.castRingHom (ZMod p)), ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hc
    intro h0
    apply hn
    have h1 := congrArg (fun q => Polynomial.coeff q n) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
  · rw [polynomialIdentity_140]; exact hP

theorem coeffDivisibility_4 (p : ℕ) [Fact p.Prime] (P : Polynomial ℤ) (hP : P.IsPrimitive) :
    ∃ n, ¬ (p : ℤ) ∣ P.coeff n := by
  by_contra hallImpl
  push Not at hallImpl
  have hd : Polynomial.C (p : ℤ) ∣ P := (Polynomial.C_dvd_iff_dvd_coeff _ _).2 hallImpl
  have hu := hP _ hd
  have h2 := Int.isUnit_iff.1 hu
  have h3 := (Fact.out : p.Prime).two_le
  omega

theorem subringClosureMem {R B : Type} [CommRing R] [CommRing B] (G : Set R) (f : Subring.closure G →+* B)
    (CoeffConstantZeroCondition : Subring B) (h : ∀ g (hg : g ∈ G), f ⟨g, Subring.subset_closure hg⟩ ∈ CoeffConstantZeroCondition)
    (a : Subring.closure G) : f a ∈ CoeffConstantZeroCondition := by
  have hle : Subring.closure G ≤ (CoeffConstantZeroCondition.comap f).map (Subring.closure G).subtype := by
    rw [Subring.closure_le]
    intro g hg
    exact ⟨⟨g, Subring.subset_closure hg⟩, h g hg, rfl⟩
  obtain ⟨a', ha', he⟩ := hle a.2
  have : a' = a := Subtype.ext he
  rw [← this]; exact ha'

theorem bEqZero_6 {B : Type} [CommRing B] [IsDomain B] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B]
    {L : Type} [Field L] (χ : B →+* L) {N : ℕ} (x y : Fin N → B)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin (ZMod p) (Set.range x)) B)
    (hind : ∀ Q : MvPolynomial (Fin N) (ZMod p), χ (MvPolynomial.aeval y Q) = 0 → Q = 0)
    (b : B) (hb : χ b = 0) : b = 0 := by
  have := halg
  by_contra hNeInProof
  have hyind : AlgebraicIndependent (ZMod p) y := by
    show Function.Injective (MvPolynomial.aeval (R := ZMod p) y)
    refine (injective_iff_map_eq_zero (MvPolynomial.aeval (R := ZMod p) y).toRingHom).2 ?_
    intro Q hQ
    exact hind Q (by rw [show MvPolynomial.aeval y Q = 0 from hQ, map_zero])
  have htrImpl : Algebra.trdeg (ZMod p) B ≤ Cardinal.mk (Fin N) :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk (ZMod p) (Set.range x)).trans Cardinal.mk_range_le
  have hB := hyind.isTranscendenceBasis_of_trdeg_le_of_finite htrImpl
  have := hB.isAlgebraic
  have algebraMapSubscheme : IsAlgebraic (Algebra.adjoin (ZMod p) (Set.range y)) b :=
    Algebra.IsAlgebraic.isAlgebraic b
  obtain ⟨r, hr0, t, ht⟩ := algebraMapSubscheme.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hNeInProof)
  have hr : (r : B) ∈ (MvPolynomial.aeval (R := ZMod p) y).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact r.2
  obtain ⟨Q, hQ⟩ := (AlgHom.mem_range _).1 hr
  have hχ : χ (MvPolynomial.aeval y Q) = 0 := by
    have e : MvPolynomial.aeval y Q = b * t := by rw [hQ]; exact ht
    rw [e, map_mul, hb, zero_mul]
  have hAevalGtElim := hind Q hχ
  apply hr0
  apply Subtype.ext
  simp [← hQ, hAevalGtElim]

theorem isAlgebraicInProof_116 (b : AlgebraicNumbersImpl) : IsAlgebraic ℤ b := by
  have h : IsAlgebraic ℚ b := Algebra.IsAlgebraic.isAlgebraic b
  exact (IsFractionRing.isAlgebraic_iff ℤ ℚ AlgebraicNumbersImpl).2 h

section tower
variable {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ)

theorem topMemAevalIdentity_2 (p : ℕ) (hp : V.valuation (p : ℂ) < 1) : (p : m.A V ⊤) ∈ m.aevalIdentity_2 V ⊤ := by
  apply Ideal.subset_span
  refine ⟨(p : AlgebraicNumbersImpl), ?_, ?_⟩
  · simpa using hp
  · simp

theorem isAlgebraicZMod_6 (K' : IntermediateField ℚ ℂ) (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) (m.A V ⊤ ⧸ m.aevalIdentity_2 V ⊤)] (u : T.R) (hu : u ∈ T.coeffEqSupport V K') (hMem_23 : u ∈ m.A V ⊤) :
    IsAlgebraic (ZMod p) (Ideal.Quotient.mk (m.aevalIdentity_2 V ⊤) ⟨u, hMem_23⟩) := by
  obtain ⟨b, -, rfl⟩ := Subring.mem_map.1 hu
  obtain ⟨P, hP0, hPb⟩ := isAlgebraicInProof_116 b
  have hSubringBound_3 : Polynomial.aeval b P.primPart = 0 := Polynomial.aeval_primPart_eq_zero hP0 hPb
  refine isAlgebraicZMod_5 p _ P.primPart ?_ (coeffDivisibility_4 p _ (Polynomial.isPrimitive_primPart P))
  have e2 : Polynomial.aeval (⟨algebraMap AlgebraicNumbersImpl T.R b, hMem_23⟩ : m.A V ⊤) P.primPart = 0 := by
    apply Subtype.ext
    calc ((Polynomial.aeval (⟨algebraMap AlgebraicNumbersImpl T.R b, hMem_23⟩ : m.A V ⊤) P.primPart : m.A V ⊤) : T.R)
        = (m.A V ⊤).subtype (Polynomial.aeval (⟨algebraMap AlgebraicNumbersImpl T.R b, hMem_23⟩ : m.A V ⊤) P.primPart) := rfl
      _ = Polynomial.aeval (algebraMap AlgebraicNumbersImpl T.R b) P.primPart :=
          polynomialIdentity_146 (m.A V ⊤).subtype (⟨algebraMap AlgebraicNumbersImpl T.R b, hMem_23⟩ : m.A V ⊤) P.primPart
      _ = algebraMap AlgebraicNumbersImpl T.R (Polynomial.aeval b P.primPart) := (polynomialIdentity_146 (algebraMap AlgebraicNumbersImpl T.R) b P.primPart).symm
      _ = ((0 : m.A V ⊤) : T.R) := by simp [hSubringBound_3]
  rw [← polynomialIdentity_146 (Ideal.Quotient.mk (m.aevalIdentity_2 V ⊤)) _ P.primPart, e2, map_zero]

theorem hgoodHaveI : SubfieldSubringCondition := by
  intro T m V p differentiableAtInProof_33 L _ χ y I hy hspImpl hind a ha
  obtain ⟨hp, K, π, s, -, hgood⟩ := differentiableAtInProof_33
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : (m.aevalIdentity_2 V ⊤).IsPrime := hgood.adjoinMembership_2
  have hp0 : ((p : ℕ) : m.A V ⊤ ⧸ m.aevalIdentity_2 V ⊤) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (m.aevalIdentity_2 V ⊤))]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (topMemAevalIdentity_2 m V p hgood.existsMvPolynomialTotalDegree.1)
  haveI : CharP (m.A V ⊤ ⧸ m.aevalIdentity_2 V ⊤) p := by
    exact (CharP.charP_iff_prime_eq_zero hp).2 hp0
  letI : Algebra (ZMod p) (m.A V ⊤ ⧸ m.aevalIdentity_2 V ⊤) := ZMod.algebra _ p
  let q := Ideal.Quotient.mk (m.aevalIdentity_2 V ⊤)
  let aevalIdentityIdeal : m.A V ⊤ ⧸ m.aevalIdentity_2 V ⊤ →+* L := Ideal.Quotient.lift (m.aevalIdentity_2 V ⊤) χ hspImpl
  let x : Fin (T.n + 1) → T.R := π.map (Int.cast : ℤ → T.R) *ᵥ m.z
  let A₀ : Subring T.R := Subring.closure ((T.coeffEqSupport V K : Set T.R) ∪ Set.range x)
  have hint : ∀ i, IsIntegral A₀ (m.z i) := hgood.mvPolynomialMemP.2.1
  have hzAImpl : ∀ i, m.z i ∈ m.A V ⊤ := fun i => Subring.subset_closure (Or.inr ⟨i, rfl⟩)
  have hxA : ∀ j, x j ∈ m.A V ⊤ := by
    intro j
    simp only [x, Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact sum_mem (fun i _ => mul_mem (intCast_mem _ _) (hzAImpl i))
  have hcst : ∀ u, u ∈ T.coeffEqSupport V K → u ∈ m.A V ⊤ := by
    intro u hu
    apply Subring.subset_closure
    left
    obtain ⟨b, hb, rfl⟩ := Subring.mem_map.1 hu
    refine Subring.mem_map.2 ⟨b, ?_, rfl⟩
    simp only [Subring.mem_comap, Subring.mem_inf] at hb ⊢
    exact ⟨hb.1, by simp⟩
  have hTopEqBy_11 : A₀ ≤ m.A V ⊤ := by
    refine Subring.closure_le.2 ?_
    rintro u (hu | ⟨j, rfl⟩)
    · exact hcst u hu
    · exact hxA j
  let submoduleInProof_41 : Fin (T.n + 1) → m.A V ⊤ ⧸ m.aevalIdentity_2 V ⊤ := fun j => q ⟨x j, hxA j⟩
  let S₀ := Algebra.adjoin (ZMod p) (Set.range submoduleInProof_41)
  let C := Subalgebra.algebraicClosure S₀ (m.A V ⊤ ⧸ m.aevalIdentity_2 V ⊤)
  have hByIdentity_595 : ∀ K' u (hu : u ∈ T.coeffEqSupport V K') (hMem_23 : u ∈ m.A V ⊤), q ⟨u, hMem_23⟩ ∈ C := by
    intro K' u hu hMem_23
    show IsAlgebraic S₀ _
    exact (isAlgebraicZMod_6 m V K' p u hu hMem_23).extendScalars (algebraMap (ZMod p) S₀).injective
  have hSubringEqBy_11 : ∀ a₀ : A₀, q (Subring.inclusion hTopEqBy_11 a₀) ∈ C := by
    intro a₀
    refine subringClosureMem _ (q.comp (Subring.inclusion hTopEqBy_11)) C.toSubring ?_ a₀
    rintro g (hg | ⟨j, rfl⟩)
    · exact hByIdentity_595 K g hg (hTopEqBy_11 (Subring.subset_closure (Or.inl hg)))
    · show IsAlgebraic S₀ _
      exact isAlgebraic_algebraMap (⟨submoduleInProof_41 j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : S₀)
  have hzC : ∀ i, q ⟨m.z i, hzAImpl i⟩ ∈ C := by
    intro i
    let ψ : A₀ →+* C := (q.comp (Subring.inclusion hTopEqBy_11)).codRestrict C hSubringEqBy_11
    obtain ⟨f, hfm, hf⟩ := hint i
    have hI : IsIntegral C (q ⟨m.z i, hzAImpl i⟩) := by
      refine ⟨f.map ψ, hfm.map ψ, ?_⟩
      rw [Polynomial.eval₂_map]
      have e1 : (algebraMap C (m.A V ⊤ ⧸ m.aevalIdentity_2 V ⊤)).comp ψ = q.comp (Subring.inclusion hTopEqBy_11) := by
        rfl
      rw [e1, ← Polynomial.hom_eval₂]
      have e2 : f.eval₂ (Subring.inclusion hTopEqBy_11) ⟨m.z i, hzAImpl i⟩ = 0 := by
        apply Subtype.ext
        have h3 := Polynomial.hom_eval₂ f (Subring.inclusion hTopEqBy_11) (m.A V ⊤).subtype ⟨m.z i, hzAImpl i⟩
        rw [show (m.A V ⊤).subtype.comp (Subring.inclusion hTopEqBy_11) = algebraMap A₀ T.R from
          RingHom.ext fun _ => rfl] at h3
        exact h3.trans hf
      rw [e2, map_zero]
    haveI : Algebra.IsAlgebraic S₀ C :=
      inferInstanceAs (Algebra.IsAlgebraic S₀ (Subalgebra.algebraicClosure S₀ (m.A V ⊤ ⧸ m.aevalIdentity_2 V ⊤)))
    show IsAlgebraic S₀ _
    exact hI.trans_isAlgebraic S₀
  have hIsAlgebraicEqBy_7 : Algebra.IsAlgebraic S₀ (m.A V ⊤ ⧸ m.aevalIdentity_2 V ⊤) := by
    refine ⟨fun b => ?_⟩
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective b
    refine subringClosureMem ((T.coeffEqSupport V ⊤ : Set T.R) ∪ Set.range m.z) q C.toSubring ?_ a'
    rintro g (hg | ⟨i, rfl⟩)
    · exact hByIdentity_595 ⊤ g hg (Subring.subset_closure (Or.inl hg))
    · exact hzC i
  haveI := hIsAlgebraicEqBy_7
  let yb : Fin (T.n + 1) → m.A V ⊤ ⧸ m.aevalIdentity_2 V ⊤ := fun b => q (y b)
  have linearIndependentInProof_55 : ∀ Q : MvPolynomial (Fin (T.n + 1)) (ZMod p),
      aevalIdentityIdeal (MvPolynomial.aeval yb Q) = 0 → Q = 0 := by
    intro Q hQ
    obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective Q
    have e : aevalIdentityIdeal (MvPolynomial.aeval yb (MvPolynomial.map (Int.castRingHom (ZMod p)) P)) =
        χ (MvPolynomial.aeval y P) := by
      rw [mvPolynomialIdentity_504 p yb P]
      exact (congrArg aevalIdentityIdeal (mvPolynomialIdentity_546 q y P)).symm
    have hQ' : χ (MvPolynomial.aeval y P) = 0 := e.symm.trans hQ
    have hdivImpl := hind P hQ'
    ext μ
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hdivImpl μ)
  have h0 := bEqZero_6 p aevalIdentityIdeal submoduleInProof_41 yb hIsAlgebraicEqBy_7 linearIndependentInProof_55 (q a) ha
  exact Ideal.Quotient.eq_zero_iff_mem.1 h0

end tower

end PureShimura.IntegralExpansions
