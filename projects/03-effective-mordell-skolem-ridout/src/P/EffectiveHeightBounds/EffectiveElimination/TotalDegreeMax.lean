module
public import P.EffectiveHeightBounds.EffectiveElimination.AevalEqZero
public import P.EffectiveHeightBounds.EffectiveElimination.DependentTotalDegreeZero

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic

namespace DependentFrobeniusDefTheory

variable {ι : Type}

variable (p : ℕ) [Fact p.Prime]

variable [Fintype ι] [DecidableEq ι] (V : DependentEqnMvPolynomialDependent ι)

private def dependentInProof_8 : V.dependent → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2) :=
  fun j => X (elimInr_22 (j : ι))

omit [Fintype ι] in
private theorem primeMemInfinitePlace [Finite ι] : ∃ N₀ infinitePlaceInProof : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (l : ι), ∃ L, AddSubmonoidTotalDegreeCondition p V 1 (p * N₀) L ∧
      V.subfieldInProof_11 p * X (elimInr_22 l) - mvPolynomialInProof_160 _ L ∈ idealWittVector_2 p V infinitePlaceInProof := by
  have := Fintype.ofFinite ι
  obtain ⟨q, hq⟩ := V.hMatrixDivisibility
  set CardSubringCondition := Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i) with cardInProof_128
  set E : ℕ := q.totalDegree + (∑ d, ∑ i, (CardSubringCondition.adjugate d i).totalDegree) +
    (∑ i, ∑ j, (pderiv j (V.eqn i)).totalDegree) + (∑ i, (V.eqn i).totalDegree) +
    V.Δ.totalDegree with hE
  refine ⟨E, E, ?_⟩
  intro p _ l
  by_cases hl : l ∈ V.dependent
  · set d : V.dependent := ⟨l, hl⟩ with hd
    let φ : MvPolynomial ι ℤ →+* MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p) :=
      (frobenius (MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p)) p).comp (map (Int.castRingHom _))
    have hφ : ∀ g, φ g = map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) g ^ p := fun g => rfl
    have hNatDegreeIdentity_16 : ∀ g, (φ g).totalDegree ≤ p * g.totalDegree := fun g => by
      rw [hφ]
      exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left p (mvPolynomialLeTotalDegree _ g))
    let ψ : MvPolynomial ι ℤ →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2) :=
      (mvPolynomialInProof_201 (ResidueGeometry.PrimeFieldClosure p)).toRingHom.comp φ
    have hψ : ∀ g, ψ g = grpOver p _ _ (map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) g) := fun g => by
      rw [grpOverEqSubfield]
      rfl
    choose h hTotalDegreeIdentity hrel using fun i => totalDegreeEqGrpOver p V i
    let dependentMvPolynomial : V.dependent → MvPolynomial ι (MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p)) := fun i =>
      ∑ j ∈ (V.dependent)ᶜ, C (φ (pderiv j (V.eqn i))) * X j + C (h i)
    let L := -(C (φ q) * ∑ i, C (φ (CardSubringCondition.adjugate d i)) * dependentMvPolynomial i)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have hS2 : ∀ i, (CardSubringCondition.adjugate d i).totalDegree ≤
        ∑ d', ∑ i', (CardSubringCondition.adjugate d' i').totalDegree := fun i =>
      (Finset.single_le_sum (f := fun i' => (CardSubringCondition.adjugate d i').totalDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun d' => ∑ i', (CardSubringCondition.adjugate d' i').totalDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ d))
    refine ⟨L, ?_, ?_⟩
    · have hS1 : ∀ i j, (pderiv j (V.eqn i)).totalDegree ≤
          ∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree := fun i j =>
        (Finset.single_le_sum (f := fun j' => (pderiv j' (V.eqn i)).totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' => ∑ j', (pderiv j' (V.eqn i')).totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      have frameInProof_2 : ∀ i, (V.eqn i).totalDegree ≤ ∑ i', (V.eqn i').totalDegree := fun i =>
        Finset.single_le_sum (f := fun i' => (V.eqn i').totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hPderivEqn : ∀ i, AddSubmonoidTotalDegreeCondition p V 1 (p * ((∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree) +
          ∑ i', (V.eqn i').totalDegree)) (dependentMvPolynomial i) := by
        intro i
        refine AddSubmonoidTotalDegreeCondition.add p V (AddSubmonoidTotalDegreeCondition.mprInProof p V _ _ fun j hj => ?_) ?_
        · refine AddSubmonoidTotalDegreeCondition.mono p V (AddSubmonoidTotalDegreeCondition.mul p V (totalDegreeInProof_2 p V _)
            (mvPolynomialSubfield_6 p V (Finset.mem_compl.1 hj))) le_rfl ?_
          have := (hNatDegreeIdentity_16 (pderiv j (V.eqn i))).trans (Nat.mul_le_mul_left p (hS1 i j))
          have h2 := Nat.mul_le_mul_left p
            (Nat.le_add_right (∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree)
              (∑ i', (V.eqn i').totalDegree))
          omega
        · refine AddSubmonoidTotalDegreeCondition.mono p V (totalDegreeInProof_2 p V _) (Nat.zero_le _) ?_
          have := (hTotalDegreeIdentity i).trans (Nat.mul_le_mul_left p (frameInProof_2 i))
          have h2 := Nat.mul_le_mul_left p
            (Nat.le_add_left (∑ i', (V.eqn i').totalDegree)
              (∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree))
          omega
      have hRangeEqInfinitePlace : AddSubmonoidTotalDegreeCondition p V 1 (p * (∑ d', ∑ i', (CardSubringCondition.adjugate d' i').totalDegree) +
          p * ((∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree) + ∑ i', (V.eqn i').totalDegree))
          (∑ i, C (φ (CardSubringCondition.adjugate d i)) * dependentMvPolynomial i) := by
        refine AddSubmonoidTotalDegreeCondition.mprInProof p V _ _ fun i _ => ?_
        refine AddSubmonoidTotalDegreeCondition.mono p V (AddSubmonoidTotalDegreeCondition.mul p V (totalDegreeInProof_2 p V _) (hPderivEqn i)) le_rfl ?_
        have := (hNatDegreeIdentity_16 (CardSubringCondition.adjugate d i)).trans (Nat.mul_le_mul_left p (hS2 i))
        omega
      refine AddSubmonoidTotalDegreeCondition.mono p V (AddSubmonoidTotalDegreeCondition.existsCharZeroIsAlgClosed p V
        (AddSubmonoidTotalDegreeCondition.mul p V (totalDegreeInProof_2 p V (φ q)) hRangeEqInfinitePlace)) le_rfl ?_
      have hq' := hNatDegreeIdentity_16 q
      have : p * q.totalDegree + (p * (∑ d', ∑ i', (CardSubringCondition.adjugate d' i').totalDegree) +
          p * ((∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree) + ∑ i', (V.eqn i').totalDegree))
          ≤ p * E := by
        rw [hE]
        nlinarith
      omega
    · refine ⟨fun i => ψ (q * CardSubringCondition.adjugate d i), fun i => ?_, ?_⟩
      · refine qMemDep (mvPolynomialMemSubmoduleDep_2 p _ (φ (q * CardSubringCondition.adjugate d i))) ?_
        have a4Impl : q.totalDegree + (CardSubringCondition.adjugate d i).totalDegree ≤ E := by
          have := hS2 i
          rw [hE]; omega
        have ackBound_2 : (φ (q * CardSubringCondition.adjugate d i)).totalDegree ≤ p * E :=
          (hNatDegreeIdentity_16 _).trans (Nat.mul_le_mul_left p ((totalDegree_mul _ _).trans a4Impl))
        have ackBound_3 : ((φ (q * CardSubringCondition.adjugate d i)).totalDegree : ℝ) ≤ p * E := by exact_mod_cast ackBound_2
        rw [div_le_iff₀ hp0]
        linarith
      · set Mat := ψ.mapMatrix CardSubringCondition with hMatEqBy
        have hadj : ∀ i, ψ (CardSubringCondition.adjugate d i) = Mat.adjugate d i := fun i => by
          rw [hMatEqBy, ← RingHom.map_adjugate]
          rfl
        have hdetImpl : V.subfieldInProof_11 p = Mat.det * ψ q := by
          rw [DependentEqnMvPolynomialDependent.subfieldInProof_11, ← hψ, hq, map_mul, RingHom.map_det]
        have hrestImpl : ∀ i, (V.evalEqZero_4 p i).coeff 1 =
            Matrix.mulVec Mat (dependentInProof_8 p V) i + mvPolynomialInProof_160 _ (dependentMvPolynomial i) := fun i => by
          rw [hrel i]
          simp only [dependentMvPolynomial, map_add, map_sum, map_mul, mvPolynomialIdentity_101, Matrix.mulVec, dotProduct,
            dependentInProof_8, hMatEqBy, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, cardInProof_128]
          rw [← Finset.sum_add_sum_compl V.dependent, ← Finset.sum_coe_sort V.dependent]
          simp only [mvPolynomialInProof_160, eval₂Hom_X', add_assoc, ← hψ]
          rfl
        have hL : mvPolynomialInProof_160 _ L =
            -(ψ q * Matrix.mulVec Mat.adjugate (fun i => mvPolynomialInProof_160 _ (dependentMvPolynomial i)) d) := by
          simp only [L, map_neg, map_mul, map_sum, mvPolynomialIdentity_101, Matrix.mulVec, dotProduct, ← hadj]
          rfl
        have key : ∑ i, ψ (q * CardSubringCondition.adjugate d i) * (V.evalEqZero_4 p i).coeff 1 =
            ψ q * Matrix.mulVec Mat.adjugate (fun i => (V.evalEqZero_4 p i).coeff 1) d := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, map_mul, hadj]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [key, show (fun i => (V.evalEqZero_4 p i).coeff 1) =
            Matrix.mulVec Mat (dependentInProof_8 p V) + (fun i => mvPolynomialInProof_160 _ (dependentMvPolynomial i))
              from funext hrestImpl,
          Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
          Matrix.one_mulVec, hL, hdetImpl]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dependentInProof_8, hd]
        ring
  · refine ⟨C (map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) V.Δ ^ p) * X l, ?_, ?_⟩
    · refine AddSubmonoidTotalDegreeCondition.mono p V (AddSubmonoidTotalDegreeCondition.mul p V (totalDegreeInProof_2 p V _) (mvPolynomialSubfield_6 p V hl))
        le_rfl ?_
      have h1 := (totalDegree_pow (map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) V.Δ) p).trans
        (Nat.mul_le_mul_left p (mvPolynomialLeTotalDegree _ V.Δ))
      have h2 : V.Δ.totalDegree ≤ E := by rw [hE]; omega
      have h3 := Nat.mul_le_mul_left p h2
      omega
    · have e : V.subfieldInProof_11 p * X (elimInr_22 l) -
          mvPolynomialInProof_160 _ (C (map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) V.Δ ^ p) * X l) = 0 := by
        rw [map_mul, mvPolynomialIdentity_101, subfieldEqMvPolynomial, map_pow]
        simp [mvPolynomialInProof_160]
      rw [e]
      exact zeroMembership_3 p V _

omit [Fintype ι] in
private theorem infinitePlaceTotalDegree (N₀ : ℕ) (infinitePlaceInProof : ℝ) (hInfinitePlaceNonneg : 0 ≤ infinitePlaceInProof) (k : ℕ)
    (hL : ∀ l, ∃ L, AddSubmonoidTotalDegreeCondition p V 1 (p * N₀) L ∧
      V.subfieldInProof_11 p * X (elimInr_22 l) - mvPolynomialInProof_160 _ L ∈ idealWittVector_2 p V infinitePlaceInProof)
    (a : ProjectiveVarietiesCondition (fun _ : ι => 2)) (ha : asIdealEqP p 1 a ≤ k) :
    SubfieldCondition p V (finsuppWeight_10 a) (finsuppWeight_8 a + finsuppWeight_10 a * (p * N₀))
      ((finsuppWeight_8 a : ℝ) / p +
        finsuppWeight_10 a * (infinitePlaceInProof + V.Δ.totalDegree + 1 + (k + N₀ * k + k))) (monomial a 1) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  induction a using Finsupp.induction with
  | zero => simpa [finsuppWeight_8, finsuppWeight_10] using subfieldCondition_3 p V
  | single_add v e a _ _ ih =>
    have h1 : asIdealEqP p 1 (Finsupp.single v e + a) = asIdealEqP p 1 (Finsupp.single v e) + asIdealEqP p 1 a :=
      map_add _ _ _
    have hsdImpl : 0 ≤ asIdealEqP p 1 (Finsupp.single v e) := degreeNonneg (fun _ => zero_le_one) _
    have iha := ih (by linarith)
    have hca := finsuppWeightIdentity_2 p (Finsupp.single v e + a)
    have e1 : finsuppWeight_10 (Finsupp.single v e + a) = e * v.1.2 + finsuppWeight_10 a := by
      rw [finsuppWeight_10, finsuppWeight_10, map_add, Finsupp.weight_single, smul_eq_mul]
    have e2 : finsuppWeight_8 (Finsupp.single v e + a) = e * (1 - v.1.2) + finsuppWeight_8 a := by
      rw [finsuppWeight_8, finsuppWeight_8, map_add, Finsupp.weight_single, smul_eq_mul]
    rw [monomial_single_add]
    rw [e1, e2] at hca ⊢
    obtain ⟨⟨l, j⟩, hj⟩ := v
    have hj' : j < 2 := hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · have h2 := SubfieldCondition.subfieldConditionElimInr p V iha l e
      simp only [mul_zero, zero_add, Nat.sub_zero, mul_one]
      refine SubfieldCondition.lamInProof_2 p V h2 (le_of_eq (by ring)) (le_of_eq ?_)
      push_cast
      ring
    · obtain ⟨L, hLbImpl, coeFinsetProd_2⟩ := hL l
      simp only [mul_one, Nat.sub_self, mul_zero, zero_add] at hca ⊢
      have hz0Impl : (0 : ℝ) ≤ (finsuppWeight_8 a : ℝ) / p := by positivity
      have hR : ((finsuppWeight_8 a + finsuppWeight_10 a * (p * N₀) + e * (p * N₀) : ℕ) : ℝ) / p +
          (finsuppWeight_10 a + e) ≤ (k + N₀ * k + k : ℕ) := by
        have constantZeroNumberField : ((e + finsuppWeight_10 a : ℕ) : ℝ) ≤ k := by push_cast at hca ⊢; linarith
        have hzkImpl : (finsuppWeight_8 a : ℝ) / p ≤ k := by push_cast at hca; linarith
        have hN : ((e + finsuppWeight_10 a : ℕ) : ℝ) * N₀ ≤ k * N₀ :=
          mul_le_mul_of_nonneg_right constantZeroNumberField (by positivity)
        push_cast at constantZeroNumberField hN ⊢
        rw [add_div, add_div]
        have : ((finsuppWeight_10 a : ℝ) * (p * N₀)) / p = finsuppWeight_10 a * N₀ := by
          field_simp
        have h' : ((e : ℝ) * (p * N₀)) / p = e * N₀ := by field_simp
        rw [this, h']
        nlinarith
      have hκ : (0 : ℝ) ≤ (finsuppWeight_8 a : ℝ) / p +
          finsuppWeight_10 a * (infinitePlaceInProof + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) := by positivity
      have h2 := SubfieldCondition.subfieldConditionInfinitePlace p V iha hκ hInfinitePlaceNonneg l L hLbImpl coeFinsetProd_2 e hR
      rw [show e + finsuppWeight_10 a = finsuppWeight_10 a + e by ring]
      refine SubfieldCondition.lamInProof_2 p V h2 (le_of_eq (by ring)) (le_of_eq ?_)
      push_cast
      ring

omit [Fintype ι] in
private theorem supportEqCoeff_2 [Finite ι] (k : ℕ) : ∃ c k₂ : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)), A ∈ submoduleDep p _ _ 1 k →
    ∃ (Q : MvPolynomial ι (MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p)))
      (B : V.dependent → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)),
      (∀ m ∈ Q.support, (∀ j ∈ V.dependent, m j = 0) ∧ m.degree ≤ k ∧
        (Q.coeff m).totalDegree ≤ p * c) ∧
      (∀ i, B i ∈ submoduleDep p _ _ 1 k₂) ∧
      V.subfieldInProof_11 p ^ k * A = mvPolynomialInProof_160 _ Q + ∑ i, B i * (V.evalEqZero_4 p i).coeff 1 := by
  obtain ⟨N₀, infinitePlaceInProof, hL⟩ := primeMemInfinitePlace V
  refine ⟨k + N₀ * k + k * V.Δ.totalDegree,
    k + (infinitePlaceInProof + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree, ?_⟩
  intro p _ A hA
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have htermImpl : ∀ a ∈ A.support, SubfieldCondition p V k (p * (k + N₀ * k + k * V.Δ.totalDegree))
      ((k + (infinitePlaceInProof + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree : ℕ) : ℝ)
      (monomial a (A.coeff a)) := by
    intro a ha
    have hda : asIdealEqP p 1 a ≤ k := (depIffSupport.1 hA) a ha
    have hc := finsuppWeightIdentity_2 p a
    have hz0Impl : (0 : ℝ) ≤ (finsuppWeight_8 a : ℝ) / p := by positivity
    have hs : (finsuppWeight_10 a : ℝ) ≤ k := by linarith
    have hzkImpl : (finsuppWeight_8 a : ℝ) / p ≤ k := by
      have : (0 : ℝ) ≤ finsuppWeight_10 a := by positivity
      linarith
    have hz' : finsuppWeight_8 a ≤ p * k := by
      have : (finsuppWeight_8 a : ℝ) ≤ p * k := by
        rw [div_le_iff₀ hp0] at hzkImpl
        linarith
      exact_mod_cast this
    have hs' : finsuppWeight_10 a ≤ k := by exact_mod_cast hs
    have h1 := infinitePlaceTotalDegree p V N₀ infinitePlaceInProof (by positivity) k (hL p) a hda
    have h2 := SubfieldCondition.subfieldConditionTotalDegree p V h1 (k - finsuppWeight_10 a)
    rw [show finsuppWeight_10 a + (k - finsuppWeight_10 a) = k by omega] at h2
    have h3 := SubfieldCondition.polynomialNatAbs p V h2 (A.coeff a)
    rw [show monomial a (A.coeff a) = C (A.coeff a) * monomial a 1 by
      rw [C_mul_monomial, mul_one]]
    refine SubfieldCondition.lamInProof_2 p V h3 ?_ ?_
    · have a1 : finsuppWeight_10 a * (p * N₀) ≤ k * (p * N₀) := Nat.mul_le_mul_right _ hs'
      have a2 : (k - finsuppWeight_10 a) * (p * V.Δ.totalDegree) ≤ k * (p * V.Δ.totalDegree) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      refine (Nat.add_le_add (Nat.add_le_add hz' a1) a2).trans (le_of_eq ?_)
      ring
    · have mulIdentity_8 : ((k - finsuppWeight_10 a : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le _ _
      have b1Impl : (finsuppWeight_10 a : ℝ) * (infinitePlaceInProof + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) ≤
          k * (infinitePlaceInProof + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      have b2Impl : ((k - finsuppWeight_10 a : ℕ) : ℝ) * V.Δ.totalDegree ≤ k * V.Δ.totalDegree :=
        mul_le_mul_of_nonneg_right mulIdentity_8 (by positivity)
      push_cast
      linarith
  have hsum : ∀ s : Finset (ProjectiveVarietiesCondition (fun _ : ι => 2)), s ⊆ A.support →
      SubfieldCondition p V k (p * (k + N₀ * k + k * V.Δ.totalDegree))
        ((k + (infinitePlaceInProof + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree : ℕ) : ℝ)
        (∑ a ∈ s, monomial a (A.coeff a)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using subfieldCondition_2 p V k _ _
    | insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha]
      exact SubfieldCondition.add p V (htermImpl a (hs (Finset.mem_insert_self _ _)))
        (ih ((Finset.subset_insert _ _).trans hs))
  have hfin := hsum A.support subset_rfl
  rw [← A.as_sum] at hfin
  obtain ⟨Q, hQ, B, hB, hBe⟩ := hfin
  refine ⟨Q, B, fun m hm => ⟨(hQ m hm).1, (hQ m hm).2.1, (hQ m hm).2.2⟩, fun i => ?_, ?_⟩
  · exact_mod_cast hB i
  · rw [← hBe]
    ring

end DependentFrobeniusDefTheory

open DependentFrobeniusDefTheory

theorem totalDegreeMax : DependentCondition_3 := by
  intro hS ι _ _ V k
  obtain ⟨T₀, K₀, p₁, hT⟩ := hS ι V
  obtain ⟨c, k₂, hE⟩ := supportEqCoeff_2 V k
  refine ⟨k + 1, k + k₂ + V.Δ.totalDegree + c + K₀, max p₁ T₀, ?_⟩
  intro p _ hp A hA hvan
  obtain ⟨Q, B, hQ, hB, hEqImpl⟩ := hE p A hA
  have hp₁ : p₁ < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hpT : T₀ ≤ p := (le_max_right _ _).trans hp.le
  have hm : ∀ m, ∃ c' : V.dependent → MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p),
      (∀ i, (c' i).totalDegree ≤ (Q.coeff m).totalDegree + K₀) ∧
      map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) V.Δ ^ T₀ * Q.coeff m =
        ∑ i, c' i * map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) (V.eqn i) :=
    fun m => hT p hp₁ (ResidueGeometry.PrimeFieldClosure p) (Q.coeff m) (fun S _ _ x hx hΔ =>
      aevalEqZero_24 p V A hvan k Q B (fun m hm => (hQ m hm).1) hEqImpl m S x hx hΔ)
  choose c' hTotalDegreeEqBy_4 matInProof_19 using hm
  set Δ' := map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) V.Δ with hValueNeZero_15
  have key : ∀ m, V.subfieldInProof_11 p * mvPolynomialInProof_201 (ResidueGeometry.PrimeFieldClosure p) (Q.coeff m) =
      ∑ i, mvPolynomialInProof_201 (ResidueGeometry.PrimeFieldClosure p) (Δ' ^ (p - T₀) * c' m i) * (V.evalEqZero_4 p i).coeff 0 := by
    intro m
    rw [subfieldEqMvPolynomial, ← map_pow, ← map_mul]
    have e : Δ' ^ p * Q.coeff m = Δ' ^ (p - T₀) * (Δ' ^ T₀ * Q.coeff m) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hpT]
    rw [e, matInProof_19 m, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeffEqMvPolynomial_3, ← map_mul, mul_assoc]
  refine ⟨fun i j => if j = 0 then
      ∑ m ∈ Q.support, modularFormInProof_6 (ResidueGeometry.PrimeFieldClosure p) m *
        mvPolynomialInProof_201 (ResidueGeometry.PrimeFieldClosure p) (Δ' ^ (p - T₀) * c' m i)
    else V.subfieldInProof_11 p * B i, ?_, ?_⟩
  · intro i j
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    by_cases hj : j = 0
    · simp only [hj, ite_true]
      refine Submodule.sum_mem _ fun m hMLeIntermediateField => ?_
      have h1 := modularFormMemSubmoduleDep p (ResidueGeometry.PrimeFieldClosure p) m
      have h2 := mvPolynomialMemSubmoduleDep_2 p (ResidueGeometry.PrimeFieldClosure p) (Δ' ^ (p - T₀) * c' m i)
      refine qMemDep (mulMemDep h1 h2) ?_
      have hdegImpl : (Δ' ^ (p - T₀) * c' m i).totalDegree ≤
          p * (V.Δ.totalDegree + c + K₀) := by
        have a1 := totalDegree_mul (Δ' ^ (p - T₀)) (c' m i)
        have a2 : (Δ' ^ (p - T₀)).totalDegree ≤ (p - T₀) * V.Δ.totalDegree :=
          (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (mvPolynomialLeTotalDegree _ _))
        have a3 := hTotalDegreeEqBy_4 m i
        have a4Impl := (hQ m hMLeIntermediateField).2.2
        have ackBound_2 : (p - T₀) * V.Δ.totalDegree ≤ p * V.Δ.totalDegree :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        have ackBound_3 : K₀ ≤ p * K₀ := Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos
        nlinarith
      have hm' : ((m.degree : ℕ) : ℝ) ≤ k := by exact_mod_cast (hQ m hMLeIntermediateField).2.1
      have hq : (((Δ' ^ (p - T₀) * c' m i).totalDegree : ℕ) : ℝ) / p ≤
          (V.Δ.totalDegree + c + K₀ : ℕ) := by
        rw [div_le_iff₀ hp0]
        have : (((Δ' ^ (p - T₀) * c' m i).totalDegree : ℕ) : ℝ) ≤
            (p : ℝ) * ((V.Δ.totalDegree + c + K₀ : ℕ) : ℝ) := by exact_mod_cast hdegImpl
        linarith
      push_cast at hq ⊢
      linarith
    · simp only [hj, ite_false]
      have h1 : V.subfieldInProof_11 p ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) 1 V.Δ.totalDegree := by
        rw [subfieldEqMvPolynomial]
        refine qMemDep (powMemDep (mvPolynomialMemSubmoduleDep_2 p _ Δ') p) ?_
        have : ((Δ'.totalDegree : ℕ) : ℝ) ≤ V.Δ.totalDegree := by
          exact_mod_cast mvPolynomialLeTotalDegree _ _
        rw [mul_div_assoc']
        rw [div_le_iff₀ hp0]
        nlinarith
      refine qMemDep (mulMemDep h1 (hB i)) ?_
      push_cast
      have : (0 : ℝ) ≤ k := by positivity
      have : (0 : ℝ) ≤ c := by positivity
      have : (0 : ℝ) ≤ K₀ := by positivity
      linarith
  · simp only [Fin.sum_univ_two, ite_true, one_ne_zero, ite_false, Fin.val_zero, Fin.val_one,
      Finset.sum_add_distrib]
    rw [pow_succ', mul_assoc, hEqImpl, mul_add, mvPolynomialEqSupport_2, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_assoc, key m, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      ring

end Arithmetic.AbelianHeights
