module
public import P.FixedDegreeWittMethod.LocalValuationBounds.BoundedDegree
public import P.FixedDegreeWittMethod.LocalValuationBounds.LeMulSelfOne
public import P.FixedDegreeWittMethod.LocalValuationBounds.MonicMvPolynomial
public import P.FixedDegreeWittMethod.LocalValuationBounds.ScaleRootsDen

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.Loc.SizedImpl
open Polynomial NumberField IsDedekindDomain Arithmetic.WittVectorMethod.Core PairFilterLogUpdateCommData

def HeightLogHeightCondition_9 {γ ι : Type} (m a : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (k e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : ι → ℚ), 1 ≤ J → (∀ g, intLogHeight (c g) ≤ J) → (∀ l, Height.logHeight₁ (t l) ≤ k * J) →
    ∃ V : ℕ, 0 < V ∧ Real.log V ≤ e * J ∧ ∀ (L : Type) [Field L] [NumberField L] (x : L),
      subInProof_4 c (fun l => (t l : L)) x m = 0 → IsIntegral ℤ (V * subInProof_4 c (fun l => (t l : L)) x a) ∧
        house (V * subInProof_4 c (fun l => (t l : L)) x a) ≤ Real.exp (e * J)

def subringInProof_173 (G : ℕ) : ℕ := subringInProof_150 G G G G G (2 ^ G) (2 ^ G)

theorem cardNatDegree {γ ι : Type} [Fintype γ] [Fintype ι] {m a : (MvPolynomial (γ ⊕ ι) ℤ)[X]} {k G : ℕ} (hm : m.Monic)
    (h₁ : ArithmeticCondition_3.NatDegreeBoundedDegreeCondition G m) (h₂ : ArithmeticCondition_3.NatDegreeBoundedDegreeCondition G a) (hk : k ≤ G) (hι : Fintype.card ι ≤ G) :
    HeightLogHeightCondition_9 m a k (subringInProof_173 G) := by
  intro J c t hJImpl hc ht
  obtain ⟨V, h0, hl, h⟩ := logEqIsIntegral γ ι m a k G (2 ^ G) (2 ^ G) hm (fun i => (h₁.2 i).1) (fun i => (h₂.2 i).1)
    (fun i => (h₁.2 i).2) (fun i => (h₂.2 i).2) J c t hJImpl hc ht
  have le : (subringInProof_150 (Fintype.card ι) k G m.natDegree a.natDegree (2 ^ G) (2 ^ G) : ℝ) * J ≤ subringInProof_173 G * J := by
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (zero_le_one.trans hJImpl)
    have := h₁.1
    have := h₂.1
    unfold subringInProof_173 subringInProof_150
    gcongr
  exact ⟨V, h0, hl.trans le, fun L _ _ x hx => ⟨(h L x hx).1, (h L x hx).2.trans (Real.exp_le_exp.2 le)⟩⟩

theorem sizeField (hNB : NumberFieldFinrankCondition_123) (hMatrixGt_3 : NumberFieldOverCondition_3) {γ σ ν η ζ φ : Type} [Fintype η] [Fintype ζ]
    (𝒜 : AlgImpl γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) (g : φ) {eXImpl eD eB E e : ℕ} {mvPolynomialInProof_12 : η → ℕ} {eRImpl eZ : ζ → ℕ}
    (hX : HeightLogHeightCondition_9 𝒜.W X k eXImpl) (hD : HeightLogHeightCondition_9 𝒜.W (C 𝒜.D) k eD) (hB : HeightLogHeightCondition_9 𝒜.W (𝒜.be g) k eB)
    (hY : ∀ j, HeightLogHeightCondition_9 𝒜.W (𝒜.y g j) k (mvPolynomialInProof_12 j)) (hR : ∀ i, HeightLogHeightCondition_9 (𝒜.idealMvPolynomial g i) X k (eRImpl i))
    (hZImpl : ∀ i, HeightLogHeightCondition_9 (𝒜.idealMvPolynomial g i) (𝒜.zzImpl g i) k (eZ i)) (hE : E = eXImpl + eD + eB + ∑ j, mvPolynomialInProof_12 j + ∑ i, eRImpl i + ∑ i, eZ i)
    (he : E + (3 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * δ * (E + 1) ≤ e) : NumberFieldIsGaloisCondition_42 𝒜 δ k g e := by
  classical
  intro J c t L _ _ _ ϑ hptImpl
  obtain ⟨hJImpl, hc, ht⟩ := hptImpl.size
  obtain ⟨hField_5, hWs, clsInProof_14, hValuePos_4⟩ := hptImpl.field
  obtain ⟨logHeightInProof_19, hD0, hsep⟩ := hptImpl.theoremProved
  have hfin : Module.finrank ℚ L ≤ δ := by rw [← IsGalois.card_aut_eq_finrank ℚ L]; exact hField_5
  have hJ0Impl : (0 : ℝ) ≤ J := by linarith
  obtain ⟨VX, hIsIntegralNatCast_5, hIsIntegralNatCast_3, hEqInProof_39⟩ := hX J c t hJImpl hc ht
  obtain ⟨sumIdentity_73, hDiscrNeMulNeZero, hSumIdentity_92, hVD⟩ := hD J c t hJImpl hc ht
  obtain ⟨spanSubmoduleZMod, hIsIntegralNatCast_2, hIsIntegralNatCast_4, hVBImpl⟩ := hB J c t hJImpl hc ht
  choose hDepInl isIntegralNatCast_2 isIntegralNatCast_3 hIndepEqMono using fun j => hY j J c t hJImpl hc ht
  choose volumeToReal_4 isIntegralNatCast_6 isIntegralNatCast_4 hDetIdentity using fun i => hR i J c t hJImpl hc ht
  choose hSubmoduleIdentity_28 isIntegralNatCast isIntegralNatCast_5 eqvInProof_56 using fun i => hZImpl i J c t hJImpl hc ht
  have algebraMapInProof_150 : polynomialAlgebraicNumbers c (AlgImpl.mvPolynomialEqAeval t L) 𝒜.D = ((polynomialAlgebraicNumbers c t 𝒜.D : ℚ) : L) := castHomMvPolynomialGt c t 𝒜.D
  have hCastNeZeroDistinct_2 : ((polynomialAlgebraicNumbers c t 𝒜.D : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.2 hD0
  have iX : ∀ y : L, subInProof_4 c (AlgImpl.mvPolynomialEqAeval t L) y 𝒜.W = 0 →
      IsIntegral ℤ ((VX : L) * y) ∧ house ((VX : L) * y) ≤ Real.exp (eXImpl * J) := by
    intro y hy
    have h := hEqInProof_39 L y hy
    rwa [show subInProof_4 c (fun l => (t l : L)) y (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) = y from eval₂_X _ _] at h
  have iR : ∀ i (y : L), subInProof_4 c (AlgImpl.mvPolynomialEqAeval t L) y (𝒜.idealMvPolynomial g i) = 0 →
      IsIntegral ℤ ((volumeToReal_4 i : L) * y) ∧ house ((volumeToReal_4 i : L) * y) ≤ Real.exp (eRImpl i * J) := by
    intro i y hy
    have h := hDetIdentity i L y hy
    rwa [show subInProof_4 c (fun l => (t l : L)) y (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) = y from eval₂_X _ _] at h
  have frameFrame : IsIntegral ℤ ((sumIdentity_73 : L) * ((polynomialAlgebraicNumbers c t 𝒜.D : ℚ) : L)) ∧
      house ((sumIdentity_73 : L) * ((polynomialAlgebraicNumbers c t 𝒜.D : ℚ) : L)) ≤ Real.exp (eD * J) := by
    have h := hVD L ϑ hValuePos_4
    rwa [show subInProof_4 c (fun l => (t l : L)) ϑ (C 𝒜.D) = ((polynomialAlgebraicNumbers c t 𝒜.D : ℚ) : L) from
      (eval₂_C _ _).trans (castHomMvPolynomialGt c t 𝒜.D)] at h
  obtain ⟨submoduleBinaryPolynomial, hPW⟩ : ∃ P : L[X], P = 𝒜.W.map (polynomialAlgebraicNumbers c (AlgImpl.mvPolynomialEqAeval t L)) := ⟨_, rfl⟩
  obtain ⟨submonoidInProof_3, hPowBound_76⟩ : ∃ P : ζ → L[X], P = fun i => (𝒜.idealMvPolynomial g i).map (polynomialAlgebraicNumbers c (AlgImpl.mvPolynomialEqAeval t L)) := ⟨_, rfl⟩
  have hMonicIdentity_5 : submoduleBinaryPolynomial.Monic := by rw [hPW]; exact 𝒜.monic.1.map _
  have hSubmonoidEqMonic : ∀ i, (submonoidInProof_3 i).Monic := fun i => by rw [hPowBound_76]; exact (𝒜.monic.2 g i).map _
  have hSplitsIdentity : submoduleBinaryPolynomial.Splits := by rw [hPW]; exact hWs
  have hSubmonoidIdentity_2 : ∀ i, (submonoidInProof_3 i).Splits := fun i => by rw [hPowBound_76]; exact clsInProof_14 g i
  have hRootsIffAlg : ∀ y, y ∈ submoduleBinaryPolynomial.roots ↔ subInProof_4 c (AlgImpl.mvPolynomialEqAeval t L) y 𝒜.W = 0 := by
    intro y; rw [mem_roots hMonicIdentity_5.ne_zero, IsRoot.def, hPW, eval_map]; rfl
  have hSubmonoidIffAlg : ∀ i y, y ∈ (submonoidInProof_3 i).roots ↔ subInProof_4 c (AlgImpl.mvPolynomialEqAeval t L) y (𝒜.idealMvPolynomial g i) = 0 := by
    intro i y; rw [mem_roots (hSubmonoidEqMonic i).ne_zero, IsRoot.def, hPowBound_76, eval_map]; rfl
  have hIsUnitEqIsUnitIffNeZero_3 : IsUnit (polynomialAlgebraicNumbers c (AlgImpl.mvPolynomialEqAeval t L) 𝒜.D) := by rw [algebraMapInProof_150]; exact isUnit_iff_ne_zero.2 hCastNeZeroDistinct_2
  have hRootsEqBy : submoduleBinaryPolynomial.roots.Nodup := by
    refine rootsNodup hMonicIdentity_5.ne_zero fun y hy => ?_
    have hy' : subInProof_4 c (AlgImpl.mvPolynomialEqAeval t L) y 𝒜.W = 0 := (hRootsIffAlg y).1 ((mem_roots hMonicIdentity_5.ne_zero).2 hy)
    rw [hPW, derivative_map, eval_map]
    exact ((logHeightInProof_19 L (AlgImpl.mvPolynomialEqAeval t L) y hIsUnitEqIsUnitIffNeZero_3 hy').1).ne_zero
  have hSubmonoidEqBy : ∀ i, (submonoidInProof_3 i).roots.Nodup := by
    intro i
    refine nodup_roots ?_
    have h := Polynomial.Separable.map (f := algebraMap ℚ L) (hsep g i)
    rw [algebraMapIdentity_256] at h
    rw [hPowBound_76]; exact h
  obtain ⟨A, hA⟩ : ∃ s : Finset L, s = submoduleBinaryPolynomial.roots.toFinset := ⟨_, rfl⟩
  obtain ⟨EsImpl, submoduleSpanInProof_53⟩ : ∃ s : ζ → Finset L, s = fun i => (submonoidInProof_3 i).roots.toFinset := ⟨_, rfl⟩
  have hAevalEqBy : ∀ y, y ∈ A ↔ subInProof_4 c (AlgImpl.mvPolynomialEqAeval t L) y 𝒜.W = 0 := by
    intro y; simp only [hA, Multiset.mem_toFinset, hRootsIffAlg]
  have hmemE : ∀ i y, y ∈ EsImpl i ↔ subInProof_4 c (AlgImpl.mvPolynomialEqAeval t L) y (𝒜.idealMvPolynomial g i) = 0 := by
    intro i y; simp only [submoduleSpanInProof_53, Multiset.mem_toFinset, hSubmonoidIffAlg]
  have hHAIdentity : Fintype.card A ≤ δ := by
    rw [Fintype.card_coe, hA]
    refine (rootsLeNatDegree submoduleBinaryPolynomial).trans ?_
    rw [hPW]; exact natDegree_map_le.trans hptImpl.deg.1
  have hCardEqFinrank : ∀ i, Fintype.card (EsImpl i) ≤ δ := by
    intro i
    rw [Fintype.card_coe, submoduleSpanInProof_53]
    refine (rootsLeNatDegree (submonoidInProof_3 i)).trans ?_
    rw [hPowBound_76]; exact natDegree_map_le.trans (hptImpl.deg.2 g i)
  have hPowEqLeRfl_4 : ∀ i (a : A), subInProof_4 c (AlgImpl.mvPolynomialEqAeval t L) (a : L) (𝒜.polynomialMvPolynomial g i) ∈ EsImpl i := fun i a =>
    (hmemE i _).2 ((logHeightInProof_19 L (AlgImpl.mvPolynomialEqAeval t L) a hIsUnitEqIsUnitIffNeZero_3 ((hAevalEqBy a).1 a.2)).2 g i)
  obtain ⟨S, hTautoIdentity_2, hCircleMap_5⟩ : ∃ S : (ptsIdentity 𝒜 g c t).InjInjectivePadicValNatData (algebraMap ℚ L) A (fun i => EsImpl i),
      (∀ a, S.Θ a = a) ∧ (∀ i σ', S.ρ i σ' = σ') := by
    refine ⟨⟨(fun a => (a : L)), (fun i σ' => (σ' : L)), (fun i a => ⟨_, hPowEqLeRfl_4 i a⟩),
      ⟨Subtype.val_injective, fun i => Subtype.val_injective⟩, ⟨?_, fun i => ?_⟩,
      (fun i a => evalIdentity_91 c t (𝒜.polynomialMvPolynomial g i) (a : L))⟩, fun _ => rfl, fun _ _ => rfl⟩
    · exact ((algebraMapIdentity_256 c t 𝒜.W).trans hPW.symm).trans (by subst hA; exact pEqRoots hMonicIdentity_5 hSplitsIdentity hRootsEqBy)
    · exact ((algebraMapIdentity_256 c t (𝒜.idealMvPolynomial g i)).trans (congrFun hPowBound_76 i).symm).trans
        (by subst submoduleSpanInProof_53; exact pEqRoots (hSubmonoidEqMonic i) (hSubmonoidIdentity_2 i) (hSubmonoidEqBy i))
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ((E : ℝ) + 1) * J := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := by rw [hH]; exact mul_nonneg (by positivity) hJ0Impl
  have hK0 : 0 ≤ (δ : ℝ) * H := mul_nonneg (Nat.cast_nonneg _) hH0
  have hELeJ : ∀ a : ℕ, a ≤ E → (a : ℝ) * J ≤ E * J := fun a ha =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hJ0Impl
  have hExpEqBy_39 : ∀ a : ℕ, a ≤ E → Real.exp (a * J) + Real.exp (a * J) ≤ Real.exp H := by
    intro a ha
    have h2 : (2 : ℝ) ≤ Real.exp J := by linarith [Real.add_one_le_exp J]
    have h3 : Real.exp (a * J) * Real.exp J ≤ Real.exp H := by
      rw [← Real.exp_add, Real.exp_le_exp, hH]; linarith [hELeJ a ha]
    nlinarith [Real.exp_pos (a * J)]
  have hExpIdentity_66 : ∀ a : ℕ, a ≤ E → Real.exp (a * J) ≤ Real.exp H := fun a ha =>
    le_trans (by linarith [Real.exp_pos (a * J)]) (hExpEqBy_39 a ha)
  have hYE : ∀ j, mvPolynomialInProof_12 j + eD ≤ E := fun j => by
    have h : mvPolynomialInProof_12 j ≤ ∑ j, mvPolynomialInProof_12 j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hRE : ∀ i, eRImpl i ≤ E := fun i => by
    have h : eRImpl i ≤ ∑ i, eRImpl i := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hZE : ∀ i, eZ i + eD ≤ E := fun i => by
    have h : eZ i ≤ ∑ i, eZ i := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hNoetherian : ∀ p : A × A, ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ (p.1 ≠ p.2 →
      IsIntegral ℤ ((N : L) / ((VX : L) * ((p.1 : L) - p.2))) ∧
      ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ ((VX : L) * ((p.1 : L) - p.2))‖) := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, by rw [Nat.cast_one, Real.log_one]; exact hK0, fun h => absurd hp h⟩
    · have h1 := iX p.1 ((hAevalEqBy _).1 p.1.2)
      have h2 := iX p.2 ((hAevalEqBy _).1 p.2.2)
      have hint : IsIntegral ℤ ((VX : L) * ((p.1 : L) - p.2)) := by rw [mul_sub]; exact h1.1.sub h2.1
      have hNeInProof : (VX : L) * ((p.1 : L) - p.2) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 hIsIntegralNatCast_5.ne') (sub_ne_zero.2 fun h => hp (Subtype.ext h))
      have hAddNonneg_2 : house ((VX : L) * ((p.1 : L) - p.2)) ≤ Real.exp H := by
        refine houseLeB (Real.exp_pos _).le fun φ => ?_
        rw [mul_sub, map_sub]
        refine (norm_sub_le _ _).trans ((add_le_add ((normLeFinrank_2 _ φ).trans h1.2)
          ((normLeFinrank_2 _ φ).trans h2.2)).trans (hExpEqBy_39 eXImpl (by omega)))
      obtain ⟨N, inlInr, hNl, hNi, hAddEqBy_5⟩ := hNB L δ _ H hfin hint hNeInProof hH0 hAddNonneg_2
      exact ⟨N, inlInr, hNl, fun _ => ⟨hNi, hAddEqBy_5⟩⟩
  choose MulIdentityElimBoundCondition hIdealDistinct_6 hNoetherian_2 hNoetherian using hNoetherian
  have realInProof_33 : ∀ i (p : EsImpl i × EsImpl i), ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ (p.1 ≠ p.2 →
      IsIntegral ℤ ((N : L) / ((volumeToReal_4 i : L) * ((p.1 : L) - p.2))) ∧
      ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ ((volumeToReal_4 i : L) * ((p.1 : L) - p.2))‖) := by
    intro i p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, by rw [Nat.cast_one, Real.log_one]; exact hK0, fun h => absurd hp h⟩
    · have h1 := iR i p.1 ((hmemE i _).1 p.1.2)
      have h2 := iR i p.2 ((hmemE i _).1 p.2.2)
      have hint : IsIntegral ℤ ((volumeToReal_4 i : L) * ((p.1 : L) - p.2)) := by rw [mul_sub]; exact h1.1.sub h2.1
      have hNeInProof : (volumeToReal_4 i : L) * ((p.1 : L) - p.2) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 (isIntegralNatCast_6 i).ne') (sub_ne_zero.2 fun h => hp (Subtype.ext h))
      have hAddNonneg_2 : house ((volumeToReal_4 i : L) * ((p.1 : L) - p.2)) ≤ Real.exp H := by
        refine houseLeB (Real.exp_pos _).le fun φ => ?_
        rw [mul_sub, map_sub]
        refine (norm_sub_le _ _).trans ((add_le_add ((normLeFinrank_2 _ φ).trans h1.2)
          ((normLeFinrank_2 _ φ).trans h2.2)).trans (hExpEqBy_39 (eRImpl i) (hRE i)))
      obtain ⟨N, inlInr, hNl, hNi, hAddEqBy_5⟩ := hNB L δ _ H hfin hint hNeInProof hH0 hAddNonneg_2
      exact ⟨N, inlInr, hNl, fun _ => ⟨hNi, hAddEqBy_5⟩⟩
  choose subringInProof_45 hCardEqBy_42 subringInProof_520 realInProof_33 using realInProof_33
  obtain ⟨PolynomialEvalCondition, hFrameFrame_2, hFrameFrame_4, hFrameFrame, hFrameFrame_3⟩ := hNB L δ _ H hfin frameFrame.1
    (mul_ne_zero (Nat.cast_ne_zero.2 hDiscrNeMulNeZero.ne') hCastNeZeroDistinct_2) hH0 (frameFrame.2.trans (hExpIdentity_66 eD (by omega)))
  have iMemRules := hVBImpl L ϑ hValuePos_4
  have hAlgDistinct : subInProof_4 c (AlgImpl.mvPolynomialEqAeval t L) ϑ (𝒜.be g) ≠ 0 := fun h => hptImpl.ne g (by
    show subInProof_4 c (AlgImpl.mvPolynomialEqAeval t L) ϑ (𝒜.be g) / polynomialAlgebraicNumbers c (AlgImpl.mvPolynomialEqAeval t L) 𝒜.D = 0
    rw [h, zero_div])
  have hSumIdentityEqExpBound : (sumIdentity_73 : ℝ) ≤ Real.exp (eD * J) := expBound_65 hDiscrNeMulNeZero hSumIdentity_92
  have hExpEqExpBound : (spanSubmoduleZMod : ℝ) ≤ Real.exp (eB * J) := expBound_65 hIsIntegralNatCast_2 hIsIntegralNatCast_4
  have hSumIdentityBound : ∀ φ : L →+* ℂ, ‖φ ((sumIdentity_73 : L) * ((spanSubmoduleZMod : L) * subInProof_4 c (AlgImpl.mvPolynomialEqAeval t L) ϑ (𝒜.be g)))‖ ≤
      Real.exp ((eD + eB : ℕ) * J) := by
    intro φ
    rw [normIdentity_69, Nat.cast_add, add_mul, Real.exp_add]
    exact mul_le_mul hSumIdentityEqExpBound ((normLeFinrank_2 _ φ).trans iMemRules.2) (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨mulIdentityEqMatrix, hSqNonnegIdentity, hIsIntegralNatCastSumIdentity_3, hIsIntegralNatCastSumIdentity, hIsIntegralNatCastSumIdentity_2⟩ := hNB L δ _ H hfin ((isIntegral_natCast sumIdentity_73 : IsIntegral ℤ (sumIdentity_73 : L)).mul iMemRules.1)
    (mul_ne_zero (Nat.cast_ne_zero.2 hDiscrNeMulNeZero.ne') (mul_ne_zero (Nat.cast_ne_zero.2 hIsIntegralNatCast_2.ne') hAlgDistinct)) hH0
    (houseLeB (Real.exp_pos _).le fun φ => (hSumIdentityBound φ).trans (hExpIdentity_66 _ (by omega)))
  obtain ⟨V, hV⟩ : ∃ V : ℕ, V = VX * sumIdentity_73 * spanSubmoduleZMod * (∏ j, hDepInl j) * (∏ i, volumeToReal_4 i) * (∏ i, hSubmoduleIdentity_28 i) *
      (PolynomialEvalCondition * mulIdentityEqMatrix * (∏ p, MulIdentityElimBoundCondition p) * ∏ i, ∏ p, subringInProof_45 i p) := ⟨_, rfl⟩
  have pYImpl : 0 < ∏ j, hDepInl j := Finset.prod_pos fun j _ => isIntegralNatCast_2 j
  have powBoundInProof_76 : 0 < ∏ i, volumeToReal_4 i := Finset.prod_pos fun i _ => isIntegralNatCast_6 i
  have completionInProof_5 : 0 < ∏ i, hSubmoduleIdentity_28 i := Finset.prod_pos fun i _ => isIntegralNatCast i
  have pAImpl : 0 < ∏ p, MulIdentityElimBoundCondition p := Finset.prod_pos fun p _ => hIdealDistinct_6 p
  have hSubringEqProdPos : ∀ i, 0 < ∏ p, subringInProof_45 i p := fun i => Finset.prod_pos fun p _ => hCardEqBy_42 i p
  have hSubringEqProdPos_2 : 0 < ∏ i, ∏ p, subringInProof_45 i p := Finset.prod_pos fun i _ => hSubringEqProdPos i
  have p1 : 0 < VX * sumIdentity_73 := Nat.mul_pos hIsIntegralNatCast_5 hDiscrNeMulNeZero
  have p2 : 0 < VX * sumIdentity_73 * spanSubmoduleZMod := Nat.mul_pos p1 hIsIntegralNatCast_2
  have p3Impl : 0 < VX * sumIdentity_73 * spanSubmoduleZMod * (∏ j, hDepInl j) := Nat.mul_pos p2 pYImpl
  have primrecGtPair : 0 < VX * sumIdentity_73 * spanSubmoduleZMod * (∏ j, hDepInl j) * (∏ i, volumeToReal_4 i) := Nat.mul_pos p3Impl powBoundInProof_76
  have primrecGt : 0 < VX * sumIdentity_73 * spanSubmoduleZMod * (∏ j, hDepInl j) * (∏ i, volumeToReal_4 i) * (∏ i, hSubmoduleIdentity_28 i) := Nat.mul_pos primrecGtPair completionInProof_5
  have q1Impl : 0 < PolynomialEvalCondition * mulIdentityEqMatrix := Nat.mul_pos hFrameFrame_2 hSqNonnegIdentity
  have q2Impl : 0 < PolynomialEvalCondition * mulIdentityEqMatrix * (∏ p, MulIdentityElimBoundCondition p) := Nat.mul_pos q1Impl pAImpl
  have q3Impl : 0 < PolynomialEvalCondition * mulIdentityEqMatrix * (∏ p, MulIdentityElimBoundCondition p) * ∏ i, ∏ p, subringInProof_45 i p := Nat.mul_pos q2Impl hSubringEqProdPos_2
  have hV0 : 0 < V := by rw [hV]; exact Nat.mul_pos primrecGt q3Impl
  have dX : VX ∣ V := ⟨sumIdentity_73 * spanSubmoduleZMod * (∏ j, hDepInl j) * (∏ i, volumeToReal_4 i) * (∏ i, hSubmoduleIdentity_28 i) *
      (PolynomialEvalCondition * mulIdentityEqMatrix * (∏ p, MulIdentityElimBoundCondition p) * ∏ i, ∏ p, subringInProof_45 i p), by rw [hV]; ring⟩
  have dBImpl : spanSubmoduleZMod * PolynomialEvalCondition ∣ V := ⟨VX * sumIdentity_73 * (∏ j, hDepInl j) * (∏ i, volumeToReal_4 i) * (∏ i, hSubmoduleIdentity_28 i) *
      (mulIdentityEqMatrix * (∏ p, MulIdentityElimBoundCondition p) * ∏ i, ∏ p, subringInProof_45 i p), by rw [hV]; ring⟩
  have hSumIdentityIdentity_3 : mulIdentityEqMatrix ∣ V := ⟨VX * sumIdentity_73 * spanSubmoduleZMod * (∏ j, hDepInl j) * (∏ i, volumeToReal_4 i) * (∏ i, hSubmoduleIdentity_28 i) *
      (PolynomialEvalCondition * (∏ p, MulIdentityElimBoundCondition p) * ∏ i, ∏ p, subringInProof_45 i p), by rw [hV]; ring⟩
  have detLaw : ∀ j, hDepInl j * PolynomialEvalCondition ∣ V := fun j => by
    obtain ⟨m, hm⟩ : hDepInl j ∣ ∏ j, hDepInl j := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    exact ⟨VX * sumIdentity_73 * spanSubmoduleZMod * m * (∏ i, volumeToReal_4 i) * (∏ i, hSubmoduleIdentity_28 i) * (mulIdentityEqMatrix * (∏ p, MulIdentityElimBoundCondition p) * ∏ i, ∏ p, subringInProof_45 i p),
      by rw [hV, hm]; ring⟩
  have inrGt : ∀ i, volumeToReal_4 i ∣ V := fun i => by
    obtain ⟨m, hm⟩ : volumeToReal_4 i ∣ ∏ i, volumeToReal_4 i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact ⟨VX * sumIdentity_73 * spanSubmoduleZMod * (∏ j, hDepInl j) * m * (∏ i, hSubmoduleIdentity_28 i) * (PolynomialEvalCondition * mulIdentityEqMatrix * (∏ p, MulIdentityElimBoundCondition p) * ∏ i, ∏ p, subringInProof_45 i p),
      by rw [hV, hm]; ring⟩
  have derivationInProof_3 : ∀ i, hSubmoduleIdentity_28 i * PolynomialEvalCondition ∣ V := fun i => by
    obtain ⟨m, hm⟩ : hSubmoduleIdentity_28 i ∣ ∏ i, hSubmoduleIdentity_28 i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact ⟨VX * sumIdentity_73 * spanSubmoduleZMod * (∏ j, hDepInl j) * (∏ i, volumeToReal_4 i) * m * (mulIdentityEqMatrix * (∏ p, MulIdentityElimBoundCondition p) * ∏ i, ∏ p, subringInProof_45 i p),
      by rw [hV, hm]; ring⟩
  have hIsIntegralNatCast : ∀ p, MulIdentityElimBoundCondition p ∣ V := fun p => by
    obtain ⟨m, hm⟩ : MulIdentityElimBoundCondition p ∣ ∏ p, MulIdentityElimBoundCondition p := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    exact ⟨VX * sumIdentity_73 * spanSubmoduleZMod * (∏ j, hDepInl j) * (∏ i, volumeToReal_4 i) * (∏ i, hSubmoduleIdentity_28 i) * (PolynomialEvalCondition * mulIdentityEqMatrix * m * ∏ i, ∏ p, subringInProof_45 i p),
      by rw [hV, hm]; ring⟩
  have hSubringIdentity_20 : ∀ i p, subringInProof_45 i p ∣ V := fun i p => by
    obtain ⟨m₁, hm₁⟩ : (∏ p, subringInProof_45 i p) ∣ ∏ i, ∏ p, subringInProof_45 i p := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨m₂, hm₂⟩ : subringInProof_45 i p ∣ ∏ p, subringInProof_45 i p := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    exact ⟨VX * sumIdentity_73 * spanSubmoduleZMod * (∏ j, hDepInl j) * (∏ i, volumeToReal_4 i) * (∏ i, hSubmoduleIdentity_28 i) * (PolynomialEvalCondition * mulIdentityEqMatrix * (∏ p, MulIdentityElimBoundCondition p) * (m₂ * m₁)),
      by rw [hV, hm₁, hm₂]; ring⟩
  have hsq : ∀ s : Finset L, Fintype.card s ≤ δ → ∑ _p : s × s, (δ : ℝ) * H ≤ δ ^ 2 * (δ * H) := by
    intro s hs
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hK0
    rw [sq]; exact_mod_cast Nat.mul_le_mul hs hs
  have hB2 : ∑ i, ∑ _p : EsImpl i × EsImpl i, (δ : ℝ) * H ≤ Fintype.card ζ * δ ^ 2 * (δ * H) := by
    calc ∑ i, ∑ _p : EsImpl i × EsImpl i, (δ : ℝ) * H ≤ ∑ _i : ζ, (δ : ℝ) ^ 2 * (δ * H) :=
          Finset.sum_le_sum fun i _ => hsq (EsImpl i) (hCardEqFinrank i)
      _ = Fintype.card ζ * δ ^ 2 * (δ * H) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hMulEqJ : (E : ℝ) * J = eXImpl * J + eD * J + eB * J + ∑ j, (mvPolynomialInProof_12 j : ℝ) * J + ∑ i, (eRImpl i : ℝ) * J +
      ∑ i, (eZ i : ℝ) * J := by
    rw [hE, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]; push_cast; ring
  have hLogIdentity_34 : Real.log V ≤ E * J + (2 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * (δ * H) := by
    have l1 := logBound_202 primrecGtPair completionInProof_5 (logBound_202 p3Impl powBoundInProof_76 (logBound_202 p2 pYImpl (logBound_202 p1 hIsIntegralNatCast_2
      (logBound_202 hIsIntegralNatCast_5 hDiscrNeMulNeZero hIsIntegralNatCast_3 hSumIdentity_92) hIsIntegralNatCast_4) (logLeSum_2 Finset.univ isIntegralNatCast_2 isIntegralNatCast_3))
      (logLeSum_2 Finset.univ isIntegralNatCast_6 isIntegralNatCast_4)) (logLeSum_2 Finset.univ isIntegralNatCast isIntegralNatCast_5)
    have l2Impl := logBound_202 q2Impl hSubringEqProdPos_2 (logBound_202 q1Impl pAImpl (logBound_202 hFrameFrame_2 hSqNonnegIdentity hFrameFrame_4 hIsIntegralNatCastSumIdentity_3)
      (logLeSum_2 Finset.univ hIdealDistinct_6 hNoetherian_2))
      (logLeSum_2 Finset.univ hSubringEqProdPos fun i => logLeSum_2 Finset.univ (hCardEqBy_42 i) (subringInProof_520 i))
    have l := logBound_202 primrecGt q3Impl l1 l2Impl
    rw [← hV] at l
    have hA2 := hsq A hHAIdentity
    linarith
  have hSubIdentity_4 : E * J + (3 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * (δ * H) ≤ (e : ℝ) * J := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 he) hJ0Impl)
    rw [hH]; push_cast; ring
  have hcoefImpl : (1 : ℝ) ≤ 3 + δ ^ 2 + Fintype.card ζ * δ ^ 2 := by
    have h1 : (0 : ℝ) ≤ Fintype.card ζ * δ ^ 2 := by positivity
    nlinarith [sq_nonneg (δ : ℝ)]
  have hmainImpl : ∀ a : ℕ, a ≤ E → (a : ℝ) * J + δ * H ≤ e * J := by
    intro a ha
    have := mul_le_mul_of_nonneg_right hcoefImpl hK0
    linarith [hELeJ a ha]
  have hExpIdentity_13 : ∀ τ : L →+* ℂ, Real.exp (-(δ * H + eD * J)) ≤ ‖τ ((polynomialAlgebraicNumbers c t 𝒜.D : ℚ) : L)‖ :=
    fun τ => expLeNorm_5 hSumIdentityEqExpBound τ (hFrameFrame_3 τ)
  refine ⟨A, fun i => EsImpl i, inferInstance, fun i => inferInstance, fun i => inferInstance, S,
    ⟨ϑ, (hAevalEqBy ϑ).2 hValuePos_4⟩, V, hTautoIdentity_2 _, hHAIdentity, hCardEqFinrank, hV0, ?_, ?_, ?_⟩
  · linarith [hLogIdentity_34]
  · intro w q hw
    dsimp only [ptsIdentity, BoundedDegreeImpl]
    simp only [hTautoIdentity_2, hCircleMap_5, aevalIdentity_396]
    refine ⟨⟨fun a => ?_, fun a a' hLeRflIdentity_4 => ?_⟩, fun i => ⟨fun σ' => ?_, fun σ' σ'' hσ => ?_⟩,
      fun a => ⟨?_, fun j => ?_⟩, fun i σ' => ?_, ?_⟩
    · exact hMatrixGt_3 L w q V _ hw hV0 (isIntegralInProof_58 dX (iX a ((hAevalEqBy _).1 a.2)).1)
    · exact (valuationBound_52 hw (hIdealDistinct_6 (a, a')) hV0 (hIsIntegralNatCast (a, a'))
        (mul_ne_zero (Nat.cast_ne_zero.2 hIsIntegralNatCast_5.ne') (sub_ne_zero.2 fun h => hLeRflIdentity_4 (Subtype.ext h)))
        (hNoetherian (a, a') hLeRflIdentity_4).1).trans (valuationBound_60 (isIntegral_natCast VX : IsIntegral ℤ (VX : L)) _)
    · exact hMatrixGt_3 L w q V _ hw hV0 (isIntegralInProof_58 (inrGt i) (iR i σ' ((hmemE i _).1 σ'.2)).1)
    · exact (valuationBound_52 hw (hCardEqBy_42 i (σ', σ'')) hV0 (hSubringIdentity_20 i (σ', σ''))
        (mul_ne_zero (Nat.cast_ne_zero.2 (isIntegralNatCast_6 i).ne') (sub_ne_zero.2 fun h => hσ (Subtype.ext h)))
        (realInProof_33 i (σ', σ'') hσ).1).trans
        (valuationBound_60 (isIntegral_natCast (volumeToReal_4 i) : IsIntegral ℤ (volumeToReal_4 i : L)) _)
    · exact hMatrixGt_3 L w q V _ hw hV0 (isIntegralInProof_58 dBImpl
        (isIntegralInProof_71 hDiscrNeMulNeZero hCastNeZeroDistinct_2 (hVBImpl L a ((hAevalEqBy _).1 a.2)).1 hFrameFrame))
    · exact hMatrixGt_3 L w q V _ hw hV0 (isIntegralInProof_58 (detLaw j)
        (isIntegralInProof_71 hDiscrNeMulNeZero hCastNeZeroDistinct_2 (hIndepEqMono j L a ((hAevalEqBy _).1 a.2)).1 hFrameFrame))
    · exact hMatrixGt_3 L w q V _ hw hV0 (isIntegralInProof_58 (derivationInProof_3 i)
        (isIntegralInProof_71 hDiscrNeMulNeZero hCastNeZeroDistinct_2 (eqvInProof_56 i L σ' ((hmemE i _).1 σ'.2)).1 hFrameFrame))
    · have h := valuationBound_52 hw hSqNonnegIdentity hV0 hSumIdentityIdentity_3
        (mul_ne_zero (Nat.cast_ne_zero.2 hDiscrNeMulNeZero.ne') (mul_ne_zero (Nat.cast_ne_zero.2 hIsIntegralNatCast_2.ne') hAlgDistinct)) hIsIntegralNatCastSumIdentity
      have e1 : (sumIdentity_73 : L) * ((spanSubmoduleZMod : L) * subInProof_4 c (AlgImpl.mvPolynomialEqAeval t L) ϑ (𝒜.be g)) =
          ((spanSubmoduleZMod : L) * ((sumIdentity_73 : L) * ((polynomialAlgebraicNumbers c t 𝒜.D : ℚ) : L))) *
            (subInProof_4 c (AlgImpl.mvPolynomialEqAeval t L) ϑ (𝒜.be g) / ((polynomialAlgebraicNumbers c t 𝒜.D : ℚ) : L)) := by
        rw [mul_div_assoc', eq_div_iff hCastNeZeroDistinct_2]; ring
      rw [e1] at h
      exact h.trans (valuationBound_60 ((isIntegral_natCast spanSubmoduleZMod : IsIntegral ℤ (spanSubmoduleZMod : L)).mul frameFrame.1) _)
  · intro τ
    dsimp only [ptsIdentity]
    simp only [hTautoIdentity_2, hCircleMap_5, aevalIdentity_396]
    refine ⟨fun a => ⟨?_, ?_, fun j => ?_, fun a' ha' => ?_⟩, fun i σ' => ⟨?_, ?_, fun σ'' hσ => ?_⟩, ?_⟩
    · exact (normLeB_6 hIsIntegralNatCast_5 (iX a ((hAevalEqBy _).1 a.2)).2 τ).trans
        (Real.exp_le_exp.2 ((le_add_of_nonneg_right hK0).trans (hmainImpl eXImpl (by omega))))
    · rw [map_div₀, norm_div]
      refine (expBound_127 (normLeB_6 hIsIntegralNatCast_2 (hVBImpl L a ((hAevalEqBy _).1 a.2)).2 τ) (hExpIdentity_13 τ)).trans
        (Real.exp_le_exp.2 ?_)
      have := hmainImpl (eB + eD) (by omega); push_cast at this; linarith
    · rw [map_div₀, norm_div]
      refine (expBound_127 (normLeB_6 (isIntegralNatCast_2 j) (hIndepEqMono j L a ((hAevalEqBy _).1 a.2)).2 τ)
        (hExpIdentity_13 τ)).trans (Real.exp_le_exp.2 ?_)
      have := hmainImpl (mvPolynomialInProof_12 j + eD) (hYE j); push_cast at this; linarith
    · have hNeInProof : a ≠ a' := fun h => ha' h.symm
      refine le_trans (Real.exp_le_exp.2 ?_)
        (expLeNorm_5 (expBound_65 hIsIntegralNatCast_5 hIsIntegralNatCast_3) τ ((hNoetherian (a, a') hNeInProof).2 τ))
      have := hmainImpl eXImpl (by omega); linarith
    · exact (normLeB_6 (isIntegralNatCast_6 i) (iR i σ' ((hmemE i _).1 σ'.2)).2 τ).trans
        (Real.exp_le_exp.2 ((le_add_of_nonneg_right hK0).trans (hmainImpl (eRImpl i) (hRE i))))
    · rw [map_div₀, norm_div]
      refine (expBound_127 (normLeB_6 (isIntegralNatCast i) (eqvInProof_56 i L σ' ((hmemE i _).1 σ'.2)).2 τ)
        (hExpIdentity_13 τ)).trans (Real.exp_le_exp.2 ?_)
      have := hmainImpl (eZ i + eD) (hZE i); push_cast at this; linarith
    · have hNeInProof : σ' ≠ σ'' := fun h => hσ h.symm
      refine le_trans (Real.exp_le_exp.2 ?_)
        (expLeNorm_5 (expBound_65 (isIntegralNatCast_6 i) (isIntegralNatCast_4 i)) τ ((realInProof_33 i (σ', σ'') hNeInProof).2 τ))
      have := hmainImpl (eRImpl i) (hRE i); linarith
    · have hden : (spanSubmoduleZMod : L) * ((sumIdentity_73 : L) * ((polynomialAlgebraicNumbers c t 𝒜.D : ℚ) : L)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 hIsIntegralNatCast_2.ne') (mul_ne_zero (Nat.cast_ne_zero.2 hDiscrNeMulNeZero.ne') hCastNeZeroDistinct_2)
      have hv0Impl : 0 < ‖τ ((spanSubmoduleZMod : L) * ((sumIdentity_73 : L) * ((polynomialAlgebraicNumbers c t 𝒜.D : ℚ) : L)))‖ :=
        norm_pos_iff.2 ((map_ne_zero τ).2 hden)
      have hvImpl : ‖τ ((spanSubmoduleZMod : L) * ((sumIdentity_73 : L) * ((polynomialAlgebraicNumbers c t 𝒜.D : ℚ) : L)))‖ ≤ Real.exp ((eB + eD : ℕ) * J) := by
        rw [normIdentity_69, Nat.cast_add, add_mul, Real.exp_add]
        exact mul_le_mul hExpEqExpBound ((normLeFinrank_2 _ τ).trans frameFrame.2) (norm_nonneg _) (Real.exp_pos _).le
      have e2 : subInProof_4 c (AlgImpl.mvPolynomialEqAeval t L) ϑ (𝒜.be g) / ((polynomialAlgebraicNumbers c t 𝒜.D : ℚ) : L) =
          (sumIdentity_73 : L) * ((spanSubmoduleZMod : L) * subInProof_4 c (AlgImpl.mvPolynomialEqAeval t L) ϑ (𝒜.be g)) /
            ((spanSubmoduleZMod : L) * ((sumIdentity_73 : L) * ((polynomialAlgebraicNumbers c t 𝒜.D : ℚ) : L))) := by
        rw [div_eq_div_iff hCastNeZeroDistinct_2 hden]; ring
      show Real.exp (-(e * J)) ≤ ‖τ (subInProof_4 c (AlgImpl.mvPolynomialEqAeval t L) ϑ (𝒜.be g) / ((polynomialAlgebraicNumbers c t 𝒜.D : ℚ) : L))‖
      rw [e2, map_div₀, norm_div]
      refine le_trans (Real.exp_le_exp.2 ?_) (expBound_131 (hIsIntegralNatCastSumIdentity_2 τ) hv0Impl hvImpl)
      have := hmainImpl (eB + eD) (by omega); push_cast at this ⊢; linarith

def subringInProof_157 (G : ℕ) : ℕ :=
  (3 + 3 * G) * subringInProof_173 (G + 1) + (3 + G ^ 2 + G * G ^ 2) * G * ((3 + 3 * G) * subringInProof_173 (G + 1) + 1)

theorem mvPolynomialLeSucc (hNB : NumberFieldFinrankCondition_123) (hMatrixGt_3 : NumberFieldOverCondition_3) : AlgCardCondition subringInProof_157 := by
  rintro γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k G g ⟨derivOfComplex, rootsInProof_2, rootsInProof_6, hEdivLtOfLtMulIdentity, -, rootsInProof_8, rootsInProof_7⟩ hG
  have up : ∀ {q : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]}, ArithmeticCondition_3.NatDegreeBoundedDegreeCondition G q → ArithmeticCondition_3.NatDegreeBoundedDegreeCondition (G + 1) q := fun h =>
    ⟨h.1.trans G.le_succ, fun i => (mvPolynomialInProof_307 _).mono (h.2 i) G.le_succ⟩
  have mvPolynomialBound_3 : ArithmeticCondition_3.NatDegreeBoundedDegreeCondition (G + 1) (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :=
    ⟨natDegree_X_le.trans (by omega), fun i => (mvPolynomialInProof_307 _).mono ((mvPolynomialInProof_307 _).natDegreeXLeCoeffX.2 i) (by omega)⟩
  have boundedDegreeMvPolynomial_6 : ArithmeticCondition_3.NatDegreeBoundedDegreeCondition G (C 𝒜.D) := ⟨by simp, fun i => by
    rw [coeff_C]
    split_ifs
    exacts [derivOfComplex, (mvPolynomialInProof_307 _).aevalIff G]⟩
  have val : ∀ {m a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]}, m.Monic → ArithmeticCondition_3.NatDegreeBoundedDegreeCondition G m → ArithmeticCondition_3.NatDegreeBoundedDegreeCondition (G + 1) a →
      HeightLogHeightCondition_9 m a k (subringInProof_173 (G + 1)) := fun hm h₁ h₂ =>
    cardNatDegree hm (up h₁) h₂ (by omega) (by rw [Fintype.card_sum]; omega)
  refine sizeField hNB hMatrixGt_3 𝒜 δ k g (val 𝒜.monic.1 rootsInProof_2 mvPolynomialBound_3) (val 𝒜.monic.1 rootsInProof_2 (up boundedDegreeMvPolynomial_6)) (val 𝒜.monic.1 rootsInProof_2 (up (rootsInProof_6 g)))
    (fun j => val 𝒜.monic.1 rootsInProof_2 (up (hEdivLtOfLtMulIdentity g j))) (fun i => val (𝒜.monic.2 g i) (rootsInProof_8 g i) mvPolynomialBound_3)
    (fun i => val (𝒜.monic.2 g i) (rootsInProof_8 g i) (up (rootsInProof_7 g i))) rfl ?_
  have h₁ : δ ≤ G := by omega
  have h₂ : Fintype.card ζ ≤ G := by omega
  have h₃ := Nat.mul_le_mul_right (subringInProof_173 (G + 1)) h₂
  have h₄ := Nat.mul_le_mul_right (subringInProof_173 (G + 1)) (by omega : Fintype.card η ≤ G)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, subringInProof_157]
  gcongr <;> linarith

end Arithmetic.WittVectorMethod.Loc.SizedImpl
