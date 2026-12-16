import P.NumberFieldHouses.EffectiveCurveHeights.Matrix
import P.NumberFieldHouses.EffectiveCurveHeights.PowerBasisAdjoinRoot
import P.NumberFieldHouses.IdealNormBounds.PolyCanonicalEmbedding

noncomputable section
namespace Arithmetic.D
open NumberField Polynomial ArithmeticProofFramework
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section Derivative
variable {R : Type} [CommRing R]

def mvPolynomialInProof_870 (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) : (MvPolynomial (Fin 2) R)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def mvPolynomialInProof_540 (G : (MvPolynomial (Fin 2) R)[X]) (α β : R) (lam : MvPolynomial (Fin 2) R) :
    (MvPolynomial (Fin 2) R)[X] :=
  C (MvPolynomial.C α) * mvPolynomialInProof_870 0 G + C (MvPolynomial.C β) * mvPolynomialInProof_870 1 G + C lam * derivative G

theorem mvPolynomialEqLam_2 {K : Type} [Field K] (G : (subringInProof_4 K)[X]) (α β : K) (lam : subringInProof_4 K) : mvPolynomialInProof_540 G α β lam = mvPolynomialLam G α β lam :=
  rfl

theorem mvPolynomialIdentity_462 (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) (j : ℕ) :
    (mvPolynomialInProof_870 i G).coeff j = MvPolynomial.pderiv i (G.coeff j) := by
  rw [mvPolynomialInProof_870, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, map_zero]

theorem mvPolynomialIdentity_657 (G : (MvPolynomial (Fin 2) R)[X]) (α β : R) (lam : MvPolynomial (Fin 2) R) (j : ℕ) :
    (mvPolynomialInProof_540 G α β lam).coeff j = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff j) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff j) + lam * (G.coeff (j + 1) * ((j : MvPolynomial (Fin 2) R) + 1)) := by
  simp only [mvPolynomialInProof_540, Polynomial.coeff_add, Polynomial.coeff_C_mul, mvPolynomialIdentity_462, Polynomial.coeff_derivative]

theorem mvPolynomialIdentity_263 {S : Type} [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) (α β : R)
    (lam : MvPolynomial (Fin 2) R) :
    (mvPolynomialInProof_540 G α β lam).map (MvPolynomial.map f) =
      mvPolynomialInProof_540 (G.map (MvPolynomial.map f)) (f α) (f β) (MvPolynomial.map f lam) := by
  ext1 j
  simp only [Polynomial.coeff_map, mvPolynomialIdentity_657, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.pderiv_map,
    map_natCast, map_one]

private theorem derivativeCoeff_2 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvPolynomialMonicMonicWittVectorData a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [Polynomial.coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · have hc : ((i : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((i : R) + 1) := by simp
    rw [hc]
    have := (hG.hom (i + 1) hi).mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : R) + 1))
    rw [add_zero, show N - (i + 1) = N - 1 - i by omega, Nat.mul_sub] at this
    exact this
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

private theorem laurentSeriesEqZero {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvPolynomialMonicMonicWittVectorData a N G) {i : ℕ}
    (hi : N ≤ i) : (derivative G).coeff i = 0 := by
  rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]

theorem mvPolynomialEqZero_25 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvPolynomialMonicMonicWittVectorData a N G) {α β : R}
    {lam : MvPolynomial (Fin 2) R} {i : ℕ} (hi : N ≤ i) : (mvPolynomialInProof_540 G α β lam).coeff i = 0 := by
  have hc0 : G.coeff (i + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)
  have hp : ∀ k : Fin 2, MvPolynomial.pderiv k (G.coeff i) = 0 := by
    intro k
    rcases eq_or_lt_of_le hi with h | h
    · rw [← h, ← hG.deg, hG.monic.coeff_natDegree]
      exact Derivation.map_one_eq_zero _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h), map_zero]
  rw [mvPolynomialIdentity_657, hp 0, hp 1, hc0]
  simp

private theorem isHomogeneousInProof_22 {φ : MvPolynomial (Fin 2) R} {m n : ℕ} (h : φ.IsHomogeneous m) (e : m = n) :
    φ.IsHomogeneous n :=
  e ▸ h

theorem mvPolynomialLam_2 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvPolynomialMonicMonicWittVectorData a N G) (ha : 1 ≤ a)
    {lam : MvPolynomial (Fin 2) R} (hlam : lam.IsHomogeneous (a - 1)) (α β : R) (i : ℕ) :
    ((mvPolynomialInProof_540 G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  rw [mvPolynomialIdentity_657]
  by_cases hi : i < N
  · obtain ⟨q, rfl⟩ : ∃ q, N = i + 1 + q := ⟨N - i - 1, by omega⟩
    have e1 : a * (i + 1 + q - i) = a * i + a + a * q - a * i := by
      rw [show i + 1 + q - i = q + 1 by omega]
      ring_nf
      omega
    have e2 : a * (i + 1 + q) = a * i + a + a * q := by ring
    have e3Impl : a * (i + 1 + q - (i + 1)) = a * q := by rw [show i + 1 + q - (i + 1) = q by omega]
    have hLe_48 := hG.hom i (by omega)
    have hG1Impl := hG.hom (i + 1) (by omega)
    rw [e3Impl] at hG1Impl
    rw [e1] at hLe_48
    have hc : ((i : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((i : R) + 1) := by simp
    rw [hc, e2]
    generalize a * i = x at *
    generalize a * q = y at *
    have t1 := isHomogeneousInProof_22 ((MvPolynomial.isHomogeneous_C _ α).mul (hLe_48.pderiv (i := 0)))
      (show 0 + (x + a + y - x - 1) = x + a + y - 1 - x by omega)
    have t2 := isHomogeneousInProof_22 ((MvPolynomial.isHomogeneous_C _ β).mul (hLe_48.pderiv (i := 1)))
      (show 0 + (x + a + y - x - 1) = x + a + y - 1 - x by omega)
    have t3Impl := isHomogeneousInProof_22 (hlam.mul (hG1Impl.mul (MvPolynomial.isHomogeneous_C _ ((i : R) + 1))))
      (show a - 1 + (y + 0) = x + a + y - 1 - x by omega)
    exact (t1.add t2).add t3Impl
  · rw [← mvPolynomialIdentity_657, mvPolynomialEqZero_25 hG (not_lt.1 hi)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem monicDeg {K : Type} [Field K] {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) : MvPolynomialMonicMonicWittVectorData a N G :=
  ⟨hG.monic, hG.deg, hG.hom⟩

theorem finrankBoundDerivative {K : Type} [Field K] {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) :
    (finrankBound G (derivative G)).IsHomogeneous (N * (a * (N - 1))) :=
  finrankBoundIsHomogeneous hG (derivativeCoeff_2 (monicDeg hG))
    (fun i hi => laurentSeriesEqZero (monicDeg hG) (by have := Nat.lt_of_mul_lt_mul_left hi; omega))

theorem finrankBoundLam {K : Type} [Field K] {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) (ha : 1 ≤ a)
    {lam : subringInProof_4 K} (hlam : lam.IsHomogeneous (a - 1)) (α β : K) :
    (finrankBound G (mvPolynomialLam G α β lam)).IsHomogeneous (N * (a * N - 1)) := by
  rw [← mvPolynomialEqLam_2]
  refine finrankBoundIsHomogeneous hG (mvPolynomialLam_2 (monicDeg hG) ha hlam α β) (fun i hi => ?_)
  refine mvPolynomialEqZero_25 (monicDeg hG) ?_
  by_contra h
  have h1 := Nat.mul_le_mul_left a (show i + 1 ≤ N by omega)
  rw [Nat.mul_add, mul_one] at h1
  generalize a * i = x at *
  generalize a * N = y at *
  omega

end Derivative

section PairFilterLogUpdateCommData
variable {F : Type} [Field F] [NumberField F]

private theorem numberFieldEqZero : house (0 : F) = 0 := by simp [house]

private theorem houseBound_43 {ι : Type} (s : Finset ι) (f : ι → F) : house (∑ i ∈ s, f i) ≤ ∑ i ∈ s, house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [numberFieldEqZero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (house_add_le _ _).trans (add_le_add_right ih _)

private theorem houseLeN (n : ℕ) : house (n : F) ≤ n := by
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).2 fun φ => ?_
  have : (canonicalEmbedding F (n : F)) φ = (n : ℂ) := by simp
  rw [this, Complex.norm_natCast]

private theorem houseLeExp_2 {x : F} {b : ℝ} (h : Real.log (max 1 (house x)) ≤ b) : house x ≤ Real.exp b := by
  calc house x ≤ max 1 (house x) := le_max_right _ _
    _ = Real.exp (Real.log (max 1 (house x))) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp b := Real.exp_le_exp.2 h

theorem logBound_139 (x y : F) :
    Real.log (max 1 (house (x * y))) ≤ Real.log (max 1 (house x)) + Real.log (max 1 (house y)) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact (house_mul_le x y).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem logLeCard_4 {ι : Type} (s : Finset ι) (f : ι → F) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, Real.log (max 1 (house (f i))) ≤ b) :
    Real.log (max 1 (house (∑ i ∈ s, f i))) ≤ b + s.card := by
  have h1 : house (∑ i ∈ s, f i) ≤ s.card * Real.exp b := by
    refine (houseBound_43 s f).trans ?_
    calc ∑ i ∈ s, house (f i) ≤ ∑ _i ∈ s, Real.exp b := Finset.sum_le_sum fun i hi => houseLeExp_2 (h i hi)
      _ = s.card * Real.exp b := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : max 1 (house (∑ i ∈ s, f i)) ≤ (s.card + 1) * Real.exp b := by
    have := Real.one_le_exp hb
    refine max_le ?_ ?_ <;> nlinarith [Real.exp_pos b]
  calc Real.log (max 1 (house (∑ i ∈ s, f i))) ≤ Real.log ((s.card + 1) * Real.exp b) :=
        Real.log_le_log (by positivity) h2
    _ = Real.log (s.card + 1) + b := by rw [Real.log_mul (by positivity) (Real.exp_pos b).ne', Real.log_exp]
    _ ≤ b + s.card := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < s.card + 1 by positivity)
        linarith

theorem logLeAdd_11 {x y : F} {b : ℝ} (hb : 0 ≤ b) (hx : Real.log (max 1 (house x)) ≤ b)
    (hy : Real.log (max 1 (house y)) ≤ b) : Real.log (max 1 (house (x + y))) ≤ b + 2 := by
  have := logLeCard_4 (Finset.univ : Finset (Fin 2)) ![x, y] hb (fun i _ => by fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two] using this

theorem logLeN_4 (n : ℕ) : Real.log (max 1 (house (n : F))) ≤ n := by
  have h := houseLeN (F := F) n
  calc Real.log (max 1 (house (n : F))) ≤ Real.log (max 1 (n : ℝ)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl h)
    _ ≤ max 1 (n : ℝ) - 1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
    _ ≤ n := by rcases le_total (1 : ℝ) n with h' | h' <;> simp [h']

private theorem supportLeTotalDegree {R : Type} [CommRing R] {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) :
    P.support.card ≤ n + 1 := by
  have hsub : P.support ⊆ (Finset.range (n + 1)).image (fun j => Finsupp.single 0 (n - j) + Finsupp.single 1 j) := by
    intro m hm
    have h := addEqQ hP hm
    rw [Finset.mem_image]
    refine ⟨m 1, Finset.mem_range.2 (by omega), ?_⟩
    ext i
    fin_cases i <;> simp <;> omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

theorem addBound_46 {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MvPolynomialMonicMonicWittVectorData a N G) (i : ℕ) {m : Fin 2 →₀ ℕ} (hm : m ∈ (G.coeff i).support) : m 0 + m 1 ≤ a * N := by
  by_cases hi : i ≤ N
  · rw [addEqQ (hG.hom i hi) hm]
    exact Nat.mul_le_mul_left a (Nat.sub_le N i)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hm
    simp at hm

theorem logLeAdd_13 {a N : ℕ} {matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : MvPolynomialMonicMonicWittVectorData a N matrixSubmoduleZMod) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (rangeConst : ∀ i m, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ)
    (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((derivative matrixSubmoduleZMod).coeff i).coeff m : 𝓞 F) : F))) ≤ Λ + N := by
  have hc : ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1) = MvPolynomial.C ((i : 𝓞 F) + 1) := by simp
  rw [Polynomial.coeff_derivative, hc, mul_comm, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · have h1 := logBound_139 ((i : F) + 1) (((matrixSubmoduleZMod.coeff (i + 1)).coeff m : 𝓞 F) : F)
    have h3 : Real.log (max 1 (house ((i : F) + 1))) ≤ N := by
      have := logLeN_4 (F := F) (i + 1)
      push_cast at this
      exact this.trans (by exact_mod_cast hi)
    push_cast
    linarith [rangeConst (i + 1) m]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    have h0 : Real.log (max 1 (house ((0 : 𝓞 F) : F))) = 0 := by simp [numberFieldEqZero]
    simp only [MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
    rw [h0]
    positivity

theorem logEqZero_3 : Real.log (max 1 (house ((0 : 𝓞 F) : F))) = 0 := by simp [numberFieldEqZero]

theorem logBound_140 (x y : 𝓞 F) : Real.log (max 1 (house ((x * y : 𝓞 F) : F))) ≤
    Real.log (max 1 (house ((x : 𝓞 F) : F))) + Real.log (max 1 (house ((y : 𝓞 F) : F))) := by
  have h : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := map_mul (algebraMap (𝓞 F) F) x y
  rw [h]
  exact logBound_139 _ _

theorem logLeAdd_41 {x y : 𝓞 F} {b : ℝ} (hb : 0 ≤ b) (hx : Real.log (max 1 (house ((x : 𝓞 F) : F))) ≤ b)
    (hy : Real.log (max 1 (house ((y : 𝓞 F) : F))) ≤ b) : Real.log (max 1 (house ((x + y : 𝓞 F) : F))) ≤ b + 2 := by
  have h : ((x + y : 𝓞 F) : F) = (x : F) + (y : F) := map_add (algebraMap (𝓞 F) F) x y
  rw [h]
  exact logLeAdd_11 hb hx hy

theorem logLeCard_10 {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, Real.log (max 1 (house ((f i : 𝓞 F) : F))) ≤ b) :
    Real.log (max 1 (house ((∑ i ∈ s, f i : 𝓞 F) : F))) ≤ b + s.card := by
  have h' : ((∑ i ∈ s, f i : 𝓞 F) : F) = ∑ i ∈ s, ((f i : 𝓞 F) : F) := map_sum (algebraMap (𝓞 F) F) f s
  rw [h']
  exact logLeCard_4 s _ hb h

theorem logLeAdd_6 (n : ℕ) : Real.log (max 1 (house (((n : 𝓞 F) + 1 : 𝓞 F) : F))) ≤ n + 1 := by
  have h : (((n : 𝓞 F) + 1 : 𝓞 F) : F) = ((n + 1 : ℕ) : F) := by
    rw [← Nat.cast_succ]
    exact map_natCast (algebraMap (𝓞 F) F) (n + 1)
  rw [h]
  exact_mod_cast logLeN_4 (F := F) (n + 1)

theorem logLeAdd_14 {a N : ℕ} {matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : MvPolynomialMonicMonicWittVectorData a N matrixSubmoduleZMod) (ha : 1 ≤ a)
    {α β : 𝓞 F} {lam : MvPolynomial (Fin 2) (𝓞 F)} (hlam : lam.IsHomogeneous (a - 1)) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (rangeConst : ∀ i m, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ)
    (hα : Real.log (max 1 (house ((α : 𝓞 F) : F))) ≤ Λ) (hβ : Real.log (max 1 (house ((β : 𝓞 F) : F))) ≤ Λ)
    (hl : ∀ m, Real.log (max 1 (house ((lam.coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((mvPolynomialInProof_540 matrixSubmoduleZMod α β lam).coeff i).coeff m : 𝓞 F) : F))) ≤
      2 * Λ + (a * N + N + a + 4 : ℕ) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have ha' : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  set b : ℝ := 2 * Λ + ((a : ℝ) * N + N + a) with hb
  have hb0Impl : 0 ≤ b := by positivity
  have haN : 0 ≤ (a : ℝ) * N := by positivity
  have hT : ∀ (k : Fin 2) (γ : 𝓞 F), Real.log (max 1 (house ((γ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house (((MvPolynomial.C γ * MvPolynomial.pderiv k (matrixSubmoduleZMod.coeff i)).coeff m : 𝓞 F) : F))) ≤ b := by
    intro k γ hγ
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv]
    by_cases hc : (matrixSubmoduleZMod.coeff i).coeff (m + Finsupp.single k 1) = 0
    · rw [hc, zero_mul, mul_zero, logEqZero_3]
      exact hb0Impl
    · have hmem : m + Finsupp.single k 1 ∈ (matrixSubmoduleZMod.coeff i).support := MvPolynomial.mem_support_iff.2 hc
      have hdegImpl := addBound_46 hG i hmem
      have hmkImpl : m k + 1 ≤ a * N := by
        fin_cases k <;> simp at hdegImpl ⊢ <;> omega
      have h1 := logBound_140 γ ((matrixSubmoduleZMod.coeff i).coeff (m + Finsupp.single k 1) * ((m k : 𝓞 F) + 1))
      have h2 := logBound_140 ((matrixSubmoduleZMod.coeff i).coeff (m + Finsupp.single k 1)) ((m k : 𝓞 F) + 1)
      have h3 := logLeAdd_6 (F := F) (m k)
      have h4 : ((m k : ℕ) : ℝ) + 1 ≤ (a : ℝ) * N := by exact_mod_cast hmkImpl
      linarith [rangeConst i (m + Finsupp.single k 1)]
  have hL : Real.log (max 1 (house (((lam * (matrixSubmoduleZMod.coeff (i + 1) * ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1))).coeff m :
      𝓞 F) : F))) ≤ b + 2 := by
    have hc : ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1) = MvPolynomial.C ((i : 𝓞 F) + 1) := by simp
    rw [hc]
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff lam, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hcard : (lam.support.card : ℝ) ≤ a := by
      have := supportLeTotalDegree hlam
      exact_mod_cast (show lam.support.card ≤ a by omega)
    have hs := logLeCard_10 lam.support
      (fun v => (MvPolynomial.monomial v (lam.coeff v) * (matrixSubmoduleZMod.coeff (i + 1) * MvPolynomial.C ((i : 𝓞 F) + 1))).coeff m)
      (b := 2 * Λ + N) (by positivity) (fun v _ => ?_)
    · linarith
    rw [MvPolynomial.coeff_monomial_mul']
    split_ifs with hvImpl
    · rw [mul_comm (matrixSubmoduleZMod.coeff (i + 1)), MvPolynomial.coeff_C_mul]
      by_cases hi : i + 1 ≤ N
      · have h1 := logBound_140 (lam.coeff v) (((i : 𝓞 F) + 1) * (matrixSubmoduleZMod.coeff (i + 1)).coeff (m - v))
        have h2 := logBound_140 ((i : 𝓞 F) + 1) ((matrixSubmoduleZMod.coeff (i + 1)).coeff (m - v))
        have h3 := logLeAdd_6 (F := F) i
        have h4 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
        linarith [hl v, rangeConst (i + 1) (m - v)]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
        simp only [MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
        rw [logEqZero_3]
        positivity
    · rw [logEqZero_3]
      positivity
  rw [mvPolynomialIdentity_657, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
  have h12 := logLeAdd_41 hb0Impl (hT 0 α hα) (hT 1 β hβ)
  have hAddNeNegZero := logLeAdd_41 (by positivity) h12 hL
  have hcast : ((a * N + N + a + 4 : ℕ) : ℝ) = (a : ℝ) * N + N + a + 4 := by push_cast; ring
  rw [hcast]
  linarith

end PairFilterLogUpdateCommData

section Main

private theorem isHomogeneousInProof_3 {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) {φ : MvPolynomial (Fin 2) R} {n : ℕ} (h : (MvPolynomial.map f φ).IsHomogeneous n) :
    φ.IsHomogeneous n := fun d hd => h (by rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff f hf])

private theorem mvPolynomialIdentity_42 {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    subringSubfield σ G = G.map (MvPolynomial.map (isReducedIdeal.comp σ)) := by
  rw [subringSubfield, Polynomial.map_map]
  congr 1
  ext <;> simp

def arithmeticInProof_74 (a N : ℕ) : ℕ := N * (a * N - 1) + N * (a * (N - 1))

def arithmeticInProof_38 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (2 * arithmeticInProof_74 a N + 2) * (cr a N d * (a * N + N + a + 6) + 2 * arithmeticInProof_74 a N + 3)

theorem hstrictPullbackRangeConst_3 {cr : ℕ → ℕ → ℕ → ℕ} (hrk : NumberFieldFinrankCondition_82) (hmapImpl : MvPolynomialMonicCondition_3) (heightLeFinrank : NumberFieldFinrankCondition_35 cr) :
    NumberFieldFinrankCondition_160 (arithmeticInProof_38 cr) := by
  intro a N d F _ _ hd matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024 Λ hΛ hSubMemIdeal hstrictPullback h01Impl rangeConst hValueEqZero_28 hSumIdentity_3 hclImpl
  classical
  have hInjectiveEqIsFractionRing : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  obtain ⟨e, he⟩ : ∃ e, N * (a * N - 1) = e := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, N * (a * (N - 1)) = D := ⟨_, rfl⟩
  have hS : arithmeticInProof_74 a N = e + D := by rw [arithmeticInProof_74, he, hD]
  have hQExpansionEqPowerSeries : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (mvPolynomialInProof_112 matrixSubmoduleZMod (derivative matrixSubmoduleZMod)) =
      finrankBound (matrixSubmoduleZMod.map (MvPolynomial.map f)) (derivative (matrixSubmoduleZMod.map (MvPolynomial.map f))) := by
    intro K _ f
    rw [hmapImpl (𝓞 F) K f matrixSubmoduleZMod (derivative matrixSubmoduleZMod) hSubMemIdeal.monic, Polynomial.derivative_map]
    rfl
  have hMvPolynomialIdentity_54 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (mvPolynomialInProof_112 matrixSubmoduleZMod (mvPolynomialInProof_540 matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024)) =
      finrankBound (matrixSubmoduleZMod.map (MvPolynomial.map f)) (mvPolynomialLam (matrixSubmoduleZMod.map (MvPolynomial.map f)) (f α₁) (f β₁) (MvPolynomial.map f mvPolynomialInProof_1024)) := by
    intro K _ f
    rw [hmapImpl (𝓞 F) K f matrixSubmoduleZMod _ hSubMemIdeal.monic, mvPolynomialIdentity_263]
    rfl
  have hAlgebraMapIdentity_24 := hQExpansionEqPowerSeries F (algebraMap (𝓞 F) F)
  have hAlgebraMapIdentity_53 := hMvPolynomialIdentity_54 F (algebraMap (𝓞 F) F)
  have hHstrictPullbackIdentity_2 := finrankBoundDerivative hstrictPullback.form
  have hHstrictPullbackIdentity := finrankBoundLam hstrictPullback.form hstrictPullback.a1 hstrictPullback.hlam (α₁ : F) (β₁ : F)
  rw [hD] at hHstrictPullbackIdentity_2
  rw [he] at hHstrictPullbackIdentity
  have hDerivativeEqIsHomogeneous : (mvPolynomialInProof_112 matrixSubmoduleZMod (derivative matrixSubmoduleZMod)).IsHomogeneous D := isHomogeneousInProof_3 hInjectiveEqIsFractionRing (by rw [hAlgebraMapIdentity_24]; exact hHstrictPullbackIdentity_2)
  have hMvPolynomialIdentity_79 : (mvPolynomialInProof_112 matrixSubmoduleZMod (mvPolynomialInProof_540 matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024)).IsHomogeneous e :=
    isHomogeneousInProof_3 hInjectiveEqIsFractionRing (by rw [hAlgebraMapIdentity_53]; exact hHstrictPullbackIdentity)
  have hIsHomogeneousIdentity_4 : mvPolynomialInProof_1024.IsHomogeneous (a - 1) := isHomogeneousInProof_3 hInjectiveEqIsFractionRing hstrictPullback.hlam
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hB0 : (0 : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hBN : (N : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ a * N + N + a + 4 by omega)
  set L : ℝ := 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ) with hL
  have hL0Impl : 0 ≤ L := by positivity
  have hLogIdentity_119 : ∀ i m, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) : F))) ≤ L := fun i m => by
    have := rangeConst i m
    linarith
  have hDerivativeIdentity_10 := heightLeFinrank a N d F hd matrixSubmoduleZMod (derivative matrixSubmoduleZMod) L hL0Impl hSubMemIdeal
    ((Polynomial.natDegree_derivative_le matrixSubmoduleZMod).trans (by rw [hSubMemIdeal.deg]; omega))
    (fun i => (derivativeCoeff_2 hSubMemIdeal i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left a (Nat.sub_le N 1))))
    hLogIdentity_119 (fun i m => by have := logLeAdd_13 hSubMemIdeal hΛ rangeConst i m; linarith)
  have hMapMulDistinct := heightLeFinrank a N d F hd matrixSubmoduleZMod (mvPolynomialInProof_540 matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024) L hL0Impl hSubMemIdeal
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => mvPolynomialEqZero_25 hSubMemIdeal hi.le)
    (fun i => (mvPolynomialLam_2 hSubMemIdeal hstrictPullback.a1 hIsHomogeneousIdentity_4 α₁ β₁ i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    hLogIdentity_119 (fun i m => by have := logLeAdd_14 hSubMemIdeal hstrictPullback.a1 hIsHomogeneousIdentity_4 hΛ rangeConst hValueEqZero_28 hSumIdentity_3 hclImpl i m; linarith)
  set l : ℝ := (cr a N d : ℝ) * (1 + L) with hl
  have hAlgebraMapNeZero : 0 ≤ l := by positivity
  have hentry : ∀ P : MvPolynomial (Fin 2) (𝓞 F), ∀ n, P.IsHomogeneous n →
      (∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ l) →
      ∀ k, Real.log (max 1 (house (((mvPolynomialPolynomial_5 P).coeff k : 𝓞 F) : F))) ≤ l := by
    intro P n hP hb k
    obtain ⟨m, hm⟩ := coeffIdentity_51 hP k
    rw [hm]
    exact hb m
  set A := matrixInProof_245 e D (mvPolynomialPolynomial_5 (mvPolynomialInProof_112 matrixSubmoduleZMod (derivative matrixSubmoduleZMod))) (mvPolynomialPolynomial_5 (mvPolynomialInProof_112 matrixSubmoduleZMod (mvPolynomialInProof_540 matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024)))
    with hA
  have hAb : ∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [hA, matrixInProof_245, Matrix.of_apply, addCasesInProof, Fin.addCases_left]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ hDerivativeEqIsHomogeneous hDerivativeIdentity_10 _
      · rw [logEqZero_3]
        exact hAlgebraMapNeZero
    | right j =>
      simp only [hA, matrixInProof_245, Matrix.of_apply, addCasesInProof, Fin.addCases_right]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ hMvPolynomialIdentity_79 hMapMulDistinct _
      · rw [logEqZero_3]
        exact hAlgebraMapNeZero
  obtain ⟨E₁, hCoeffMemExpBound, hAddBound_38, hHouse_16⟩ := hrk d F hd (e + D) (e + D) A l hAlgebraMapNeZero hAb
  set A₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => (mvPolynomialPolynomial_5 (mvPolynomialInProof_112 matrixSubmoduleZMod (derivative matrixSubmoduleZMod))).coeff D
    with hA₀
  obtain ⟨E₂, monicInProof_35, naturalInProof_80, hHentry_2⟩ := hrk d F hd 1 1 A₀ l hAlgebraMapNeZero (fun _ _ => hentry _ _ hDerivativeEqIsHomogeneous hDerivativeIdentity_10 D)
  refine ⟨E₁ * E₂, mul_ne_zero hCoeffMemExpBound monicInProof_35, ?_, ?_⟩
  ·
    have hw : (1 : ℝ) ≤ 1 + Λ := by linarith
    have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hM0Impl : (0 : ℝ) ≤ ((e + D : ℕ) : ℝ) := Nat.cast_nonneg _
    have hCastNonnegIdentity_3 : (0 : ℝ) ≤ (cr a N d : ℝ) := Nat.cast_nonneg _
    set C : ℝ := (cr a N d : ℝ) * (((a * N + N + a + 4 : ℕ) : ℝ) + 2) with hC
    have hC0Impl : 0 ≤ C := by positivity
    have hContDiffAtIdentity : l ≤ C * (1 + Λ) := by
      have h1 : (1 : ℝ) + L ≤ (((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ) := by
        rw [hL]
        nlinarith
      calc l = (cr a N d : ℝ) * (1 + L) := rfl
        _ ≤ (cr a N d : ℝ) * ((((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ)) :=
          mul_le_mul_of_nonneg_left h1 hCastNonnegIdentity_3
        _ = C * (1 + Λ) := by rw [hC]; ring
    have logInProof_152 : Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) ≤ (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1 by positivity)
      nlinarith
    have hLogIdentity_3 : Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤ (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by positivity)
      push_cast at this ⊢
      nlinarith
    have h1 : intLogHeight E₁ ≤ (d : ℝ) * (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ)) *
        ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      hAddBound_38.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have h2 : intLogHeight E₂ ≤ (d : ℝ) * (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      naturalInProof_80.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have hG : ((arithmeticInProof_38 cr a N d : ℕ) : ℝ) = (d : ℝ) * (2 * ((e + D : ℕ) : ℝ) + 2) *
        ((cr a N d : ℝ) * (((a * N + N + a + 4 : ℕ) : ℝ) + 2) + 2 * ((e + D : ℕ) : ℝ) + 3) := by
      simp only [arithmeticInProof_38, hS]
      push_cast
      ring
    calc intLogHeight (E₁ * E₂) ≤ intLogHeight E₁ + intLogHeight E₂ := modularFormCard.arithmeticBound _ _
      _ ≤ _ := add_le_add h1 h2
      _ = ((arithmeticInProof_38 cr a N d : ℕ) : ℝ) * (1 + Λ) := by
        rw [hG, hC]
        push_cast
        ring
  ·
    intro p _ σ hFinrankEqBy _ h hh1Impl hh2Impl
    set φp : 𝓞 F →+* PrimeFieldClosure p := isReducedIdeal.comp σ with hAevalIdentity_39
    have hMulPosIdentity_6 : ((E₁ : ℤ) : PrimeFieldClosure p) ≠ 0 := by
      intro h0
      rw [CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p] at h0
      exact hFinrankEqBy (dvd_mul_of_dvd_left h0 _)
    have hNeZeroDistinct_4 : ((E₂ : ℤ) : PrimeFieldClosure p) ≠ 0 := by
      intro h0
      rw [CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p] at h0
      exact hFinrankEqBy (dvd_mul_of_dvd_right h0 _)
    have hred := mvPolynomialIdentity_42 σ matrixSubmoduleZMod
    have hMvPolynomialIdentity_20 : MvPolynomial.map φp (mvPolynomialInProof_112 matrixSubmoduleZMod (derivative matrixSubmoduleZMod)) =
        finrankBound (subringSubfield σ matrixSubmoduleZMod) (derivative (subringSubfield σ matrixSubmoduleZMod)) := by
      rw [hred]
      exact hQExpansionEqPowerSeries (PrimeFieldClosure p) φp
    have hMvPolynomialEqFinrankBound : MvPolynomial.map φp (mvPolynomialInProof_112 matrixSubmoduleZMod (mvPolynomialInProof_540 matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024)) = finrankBound (subringSubfield σ matrixSubmoduleZMod)
        (mvPolynomialLam (subringSubfield σ matrixSubmoduleZMod) (isReducedIdeal (σ α₁)) (isReducedIdeal (σ β₁)) (mvPolynomialInProof_1024.map (isReducedIdeal.comp σ))) := by
      rw [hred]
      exact hMvPolynomialIdentity_54 (PrimeFieldClosure p) φp
    rw [← hMvPolynomialIdentity_20] at hh1Impl
    rw [← hMvPolynomialEqFinrankBound] at hh2Impl
    have hHouse_6 := hDerivativeEqIsHomogeneous.map φp
    have hHouse_7 := hMvPolynomialIdentity_79.map φp
    have hAlgebraMapDistinct_10 : algebraMap (𝓞 F) F ((mvPolynomialPolynomial_5 (mvPolynomialInProof_112 matrixSubmoduleZMod (derivative matrixSubmoduleZMod))).coeff D) ≠ 0 := by
      rw [← Polynomial.coeff_map, mvPolynomialIdentity_61, hAlgebraMapIdentity_24, ← mvPolynomialEqCoeff_5 hHstrictPullbackIdentity_2]
      exact h01Impl
    have hMvPolynomialDistinct_10 : MvPolynomial.eval ![0, 1] (MvPolynomial.map φp (mvPolynomialInProof_112 matrixSubmoduleZMod (derivative matrixSubmoduleZMod))) ≠ 0 := by
      rw [mvPolynomialEqCoeff_5 hHouse_6, ← mvPolynomialIdentity_61, Polynomial.coeff_map]
      intro h0
      have hr := hHentry_2 (PrimeFieldClosure p) φp hNeZeroDistinct_4
      have hz : A₀.map φp = 0 := by
        ext i j
        simp [hA₀, h0]
      rw [hz, Matrix.rank_zero] at hr
      have hunit : IsUnit (A₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        exact isUnit_iff_ne_zero.2 (by simpa [hA₀] using hAlgebraMapDistinct_10)
      rw [Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have hk1Impl := totalDegreeLeNatDegree hHouse_6 hMvPolynomialDistinct_10 hh1Impl
    have hMvPolynomialDistinct_7 : mvPolynomialPolynomial_5 (MvPolynomial.map φp (mvPolynomialInProof_112 matrixSubmoduleZMod (derivative matrixSubmoduleZMod))) ≠ 0 := by
      intro h0
      apply hMvPolynomialDistinct_10
      rw [mvPolynomialEqCoeff_5 hHouse_6, h0, Polynomial.coeff_zero]
    have hD1 := natDegreeLeAdd_2 (e := e) ((natDegreeLeTotalDegree_2 _).trans hHouse_6.totalDegree_le) hMvPolynomialDistinct_7
      ((natDegreeLeTotalDegree_2 _).trans hHouse_7.totalDegree_le) (map_dvd mvPolynomialPolynomial_5 hh1Impl) (map_dvd mvPolynomialPolynomial_5 hh2Impl)
    have hLamMembership : A.map φp = matrixInProof_245 e D (mvPolynomialPolynomial_5 (MvPolynomial.map φp (mvPolynomialInProof_112 matrixSubmoduleZMod (derivative matrixSubmoduleZMod))))
        (mvPolynomialPolynomial_5 (MvPolynomial.map φp (mvPolynomialInProof_112 matrixSubmoduleZMod (mvPolynomialInProof_540 matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024)))) := by
      rw [hA, matrixIdentity_222, mvPolynomialIdentity_61, mvPolynomialIdentity_61]
    have hAF : A.map (algebraMap (𝓞 F) F) = matrixInProof_245 e D
        (mvPolynomialPolynomial_5 (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))))
        (mvPolynomialPolynomial_5 (finrankBound (subringInProof_40 matrixSubmoduleZMod) (mvPolynomialLam (subringInProof_40 matrixSubmoduleZMod) (α₁ : F) (β₁ : F) (mvPolynomialInProof_1024.map (algebraMap (𝓞 F) F))))) := by
      rw [hA, matrixIdentity_222, mvPolynomialIdentity_61, mvPolynomialIdentity_61, hAlgebraMapIdentity_24, hAlgebraMapIdentity_53]
    have hcF : (mvPolynomialPolynomial_5 (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod)))).coeff D ≠ 0 := by
      rw [← mvPolynomialEqCoeff_5 hHstrictPullbackIdentity_2]
      exact h01Impl
    have hMvPolynomialIdentity_17 : (mvPolynomialPolynomial_5 (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod)))).natDegree = D :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ((natDegreeLeTotalDegree_2 _).trans hHstrictPullbackIdentity_2.totalDegree_le) hcF
    have hFinrankBoundDistinct : mvPolynomialPolynomial_5 (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hcF
      exact hcF rfl
    have hD2Impl := addLeGcd (e := e) hMvPolynomialIdentity_17 hFinrankBoundDistinct ((natDegreeLeTotalDegree_2 _).trans hHstrictPullbackIdentity.totalDegree_le)
    have hC := gcdStrictBound hHstrictPullbackIdentity_2 hHstrictPullbackIdentity hstrictPullback.R hFinrankBoundDistinct
    have hrank := hHouse_16 (PrimeFieldClosure p) φp hMulPosIdentity_6
    rw [hLamMembership, hAF] at hrank
    omega

end Main

end Arithmetic.D
