import P.NumberFieldAbc.FixedDegreeInequality.TowerConstants
import P.NumberFieldAbc.FixedDegreeInequality.FactorialConditionCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial NumberField Module ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm modularFormCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps Arithmetic.RelativeForm
open Arithmetic.One (lead AbsoluteValueMatrixCondition MatrixLeadCondition_2 factorialInProof_3)
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open AbcStatement (ht)
open Fintype (card)

namespace CardConditionLenConditionCondition_3

theorem boundedDegree {σ : Type} {g g' : ℕ} {Q : MvPolynomial σ ℤ} (h : Bounded g Q) (hg : g ≤ g') :
    Bounded g' Q :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem boundedDegree_42 {σ : Type} {r : ℕ} {𝓛 : IsAlgClosedCharZeroCondition_2 σ r} {g g' : ℕ} (h : 𝓛.CardNatAbsCondition g) (hg : g ≤ g') :
    𝓛.CardNatAbsCondition g' :=
  ⟨h.1.trans hg, fun i => boundedDegree (h.2.1 i) hg, fun i => boundedDegree (h.2.2 i) hg⟩

theorem boundedDegree_60 {γ ι ζ φ μ κ : Type} {𝒜 : MvPolynomialLenData γ ι ζ φ μ κ} {g g' : ℕ} (h : 𝒜.CardNatAbsCondition g)
    (hg : g ≤ g') :
    𝒜.CardNatAbsCondition g' :=
  ⟨boundedDegree h.1 hg, fun j f i => boundedDegree (h.2.1 j f i) hg, fun j f =>
      boundedDegree (h.2.2.1 j f) hg,
    fun i => boundedDegree (h.2.2.2 i) hg⟩

variable {s r : ℕ} {φ R : Type} [CommRing R] {P : ShapeKindData s r φ} {z : IterateClass s r φ R}

theorem lenInProof_9 {W T θ g g' : ℕ} (h : P.NumberFieldLogHeightCondition W T θ g) (hg : g ≤ g') : P.NumberFieldLogHeightCondition W T θ g' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun j =>
      ⟨(h.2.2.2.2.1 j).1.trans hg, fun k => ((h.2.2.2.2.1 j).2 k).trans hg⟩,
    h.2.2.2.2.2⟩

theorem lenInProof_2 {q q' : R → Prop} (hq : ∀ a, q a → q' a) (h : P.FieldIdentitySubmatrixCondition z q) : P.FieldIdentitySubmatrixCondition z q' :=
  ⟨fun l => hq _ (h.1 l), fun a => ⟨hq _ (h.2.1 a).1, hq _ (h.2.1 a).2⟩,
    fun j => ⟨hq _ (h.2.2 j).1, fun f i => hq _ ((h.2.2 j).2 f i)⟩⟩

omit [CommRing R] in
theorem lenInProof_8 {q q' : R → Prop} (hq : ∀ a, q a → q' a) (h : P.EvalIdentityShapeCondition z q) :
    P.EvalIdentityShapeCondition z q' :=
  ⟨fun l => ⟨hq _ (h.1 l).1, fun k => hq _ ((h.1 l).2 k)⟩, fun a =>
      ⟨hq _ (h.2.1 a).1, hq _ (h.2.1 a).2⟩,
    fun j f i => hq _ (h.2.2 j f i)⟩

theorem valueNeZero_159 {F : Type} [Field F] {P : ShapeKindData s r φ} {z : IterateClass s r φ F} {D W T e t : ℕ}
    (hz : P.SignIdentityWittVectorCondition z D W T e t) (hu : P.FieldIdentitySubmatrixCondition z (· ≠ 0)) (j : Option (Fin (s + 1))) (f : φ) :
        z.β j f ≠ 0 := by
  rcases j with _ | j
  · rw [(hz.2 f).2.1]; exact pow_ne_zero _ (hu.1 _)
  · intro h0
    have hj := ((hz.2 f).2.2 j).2.2.2
    rw [h0, zero_mul, zero_mul] at hj
    refine (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => hu.1 l))
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (hu.2.2 j).2 f i))) hj.symm

theorem cardBound_49 {s r K : ℕ} (hK : s + r ≤ K) : card (LeadCarrier s r) + 1 ≤ 5 * (K + 1) ^ 2 := by
  simp only [LeadCarrier, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
  nlinarith

theorem lenLeY {K s r l D W len hContDiffEqContDiffFst twoInProof_2 subalgebraMatrixOfReal Y : ℕ} (hK : s + r ≤ K)
    (hY : Y = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1))
    (hlen : len ≤ 10 * (2 ^ l + 1) * ((s + r + 1) * (D + 2)) ^ 3)
    (hAddBound_27 : hContDiffEqContDiffFst ≤ (twoInProof_2 + 1) * (s + r + 2) ^ 3)
    (hAddBound_29 : twoInProof_2 ≤ (W + 2) ^ (4 * K)) (hAddBound_21 : subalgebraMatrixOfReal + 1 ≤ 5 * (K + 1) ^ 2) :
    2 ^ l + 1 + len + hContDiffEqContDiffFst + r * (s + 1) + (s + 1 + 1) * (twoInProof_2 + 1) * (subalgebraMatrixOfReal + 1) ≤ Y := by
  have c1 : len ≤ 10 * (2 ^ l + 1) * ((K + 1) * (D + 2)) ^ 3 := hlen.trans (by gcongr)
  have c2 : hContDiffEqContDiffFst ≤ ((W + 2) ^ (4 * K) + 1) * (K + 2) ^ 3 := hAddBound_27.trans (by gcongr)
  have c3Impl : r * (s + 1) ≤ K * (K + 1) := by gcongr <;> omega
  have ofNatCond : (s + 1 + 1) * (twoInProof_2 + 1) * (subalgebraMatrixOfReal + 1) ≤
      (K + 2) * ((W + 2) ^ (4 * K) + 1) * (5 * (K + 1) ^ 2) := by
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hAddBound_21
  have hX : 2 ^ l + 1 ≤ (2 ^ l + 1) * ((K + 1) * (D + 2)) ^ 3 :=
    Nat.le_mul_of_pos_right _ (pow_pos (by positivity) _)
  rw [hY]
  linarith

theorem totalDegreeBound_2 {π ι R : Type} [CommRing R] (c : π → R) (P : MvPolynomial (π ⊕ ι) ℤ) :
    (subst c P).totalDegree ≤ P.totalDegree := by
  unfold subst
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [show (algebraMap ℤ (MvPolynomial ι R)) (P.coeff a) =
      C ((P.coeff a : R)) by simp, totalDegree_C, zero_add]
  unfold Finsupp.prod
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree ha)
  unfold Finsupp.sum
  refine Finset.sum_le_sum fun v _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  rcases v with v | v
  · simp [totalDegree_C]
  · have hX : (X v : MvPolynomial ι R).totalDegree ≤ 1 := by
      rcases subsingleton_or_nontrivial R with h | h
      · simp [Subsingleton.elim (X v : MvPolynomial ι R) 0]
      · simp [totalDegree_X]
    simpa using Nat.mul_le_mul_left (a (Sum.inr v)) hX

theorem unfoldMvPolynomialGt {π ι R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (c : π → R)
    (P : MvPolynomial (π ⊕ ι) ℤ) : (subst c P).map f = subst (fun g => f (c g)) P := by
  unfold subst
  have : (MvPolynomial.map f).comp (aeval (R := ℤ)
      (Sum.elim (fun k => C (c k)) (X : ι → MvPolynomial ι R))).toRingHom
      = (aeval (R := ℤ) (Sum.elim (fun k => C (f (c k)))
          (X : ι → MvPolynomial ι R'))).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun v => ?_
    · simp
    · rcases v with v | v <;> simp
  exact congrArg (fun φ : MvPolynomial (π ⊕ ι) ℤ →+* MvPolynomial ι R' => φ P) this

theorem unfoldMvPolynomialGt_2 {σ ν R R' : Type} [Fintype ν] [DecidableEq ν] [CommRing R] [CommRing R']
    (f : R →+* R')
    (ρ : ν → MvPolynomial (σ ⊕ ν) R) : (matrixDependent ρ).map f = matrixDependent fun i => (ρ i).map f := by
  unfold matrixDependent
  rw [show (MvPolynomial.map f) _ = (MvPolynomial.map f : MvPolynomial (σ ⊕ ν) R →+* _) _ from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [pderiv_map]

section Span
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

theorem gcongrInProof_2 (hL : UniformlyEncardCondition.PrimeCharPCondition_2) {c c' : ℕ} {a : WittVector p S}
    (h : OfEquivEquivCondition p K n w c a)
    (hc : c ≤ c') : OfEquivEquivCondition p K n w c' a := fun j hj => by
  have hle : (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤
      (c' : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by
    gcongr
  exact (hL p K n η S w).1 hle (h j hj)

private theorem wittVector_27 (hL : UniformlyEncardCondition.PrimeCharPCondition_2) (c : ℕ) (m : ℤ) :
    OfEquivEquivCondition p K n w c (m : WittVector p S) :=
  gcongrInProof_2 hL (c := 0) (by simpa using (hL p K n η S w).2.2.2.2.1 m) (Nat.zero_le c)

private theorem wittVectorAlgebraMap_2 (hL : UniformlyEncardCondition.PrimeCharPCondition_2) (a : WittVector p K) :
    OfEquivEquivCondition p K n w ((0 : ℕ) : ℝ) (WittVector.map (algebraMap K S) a) := fun j _ => by
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one]
  refine Submodule.smul_mem _ _ ?_
  simpa using (hL p K n η S w).2.1

private theorem lenInProof (hL : UniformlyEncardCondition.PrimeCharPCondition_2) {c c' : ℕ} {a b : WittVector p S}
    (ha : OfEquivEquivCondition p K n w c a)
    (hb : OfEquivEquivCondition p K n w c' b) : OfEquivEquivCondition p K n w (c + c' : ℕ) (a * b) :=
  (hL p K n η S w).2.2.2.2.2.2.1 c c' a b ha hb

private theorem sumMembership_4 (hL : UniformlyEncardCondition.PrimeCharPCondition_2) {c : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → WittVector p S)
    (h : ∀ i ∈ s, OfEquivEquivCondition p K n w c (f i)) : OfEquivEquivCondition p K n w c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (OfEquivEquivCondition p K n w c)
      (fun _ _ ha hb => ((hL p K n η S w).2.2.2.2.2.1 c _ _ ha hb).1)
    (by simpa using wittVector_27 hL (w := w) c 0) h

private theorem wittVectorSucc (hL : UniformlyEncardCondition.PrimeCharPCondition_2) {c : ℕ} {a : WittVector p S}
    (ha : OfEquivEquivCondition p K n w c a) (m : ℕ) :
    OfEquivEquivCondition p K n w (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using wittVector_27 hL (w := w) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact lenInProof hL ih ha

private theorem cardMembership_2 (hL : UniformlyEncardCondition.PrimeCharPCondition_2) {ι : Type} [DecidableEq ι] (s : Finset ι)
    (c : ι → ℕ)
    (f : ι → WittVector p S) (h : ∀ i ∈ s, OfEquivEquivCondition p K n w (c i) (f i)) :
    OfEquivEquivCondition p K n w (∑ i ∈ s, c i : ℕ) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using wittVector_27 hL (w := w) 0 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact lenInProof hL (h i (Finset.mem_insert_self i s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Span

theorem elimGt_23 (hL : UniformlyEncardCondition.PrimeCharPCondition_2) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    {S : Type}
    [CommRing S] [Algebra K S] (n : ℕ) {γ ι : Type} (c : γ → WittVector p K)
        (x : ι → WittVector p S)
    (E : WittVector p S) (A : MvPolynomial (γ ⊕ ι) ℤ) :
    OfEquivEquivCondition p K n (fun o : Option ι => o.elim E x) ((A.totalDegree + 1 : ℕ) : ℝ)
      (E * derivationInProof_2 (fun g => WittVector.map (algebraMap K S) (c g)) x A) := by
  classical
  set w : Option ι → WittVector p S := fun o => o.elim E x
  have hvar : ∀ v : γ ⊕ ι, OfEquivEquivCondition p K n w ((1 : ℕ) : ℝ)
      (Sum.elim (fun g => WittVector.map (algebraMap K S) (c g)) x v) := by
    rintro (g | l)
    · exact gcongrInProof_2 hL (wittVectorAlgebraMap_2 hL (c g)) zero_le_one
    · exact_mod_cast (hL p K n (Option ι) S w).2.2.2.1 (some l)
  have hA : OfEquivEquivCondition p K n w (A.totalDegree : ℝ)
      (derivationInProof_2 (fun g => WittVector.map (algebraMap K S) (c g)) x A) := by
    unfold derivationInProof_2
    rw [coe_eval₂Hom, eval₂_eq]
    refine sumMembership_4 hL _ _ fun d hd => ?_
    refine gcongrInProof_2 hL (c := 0 + ∑ i ∈ d.support, d i * 1)
      (lenInProof hL (wittVector_27 hL _ _)
          (cardMembership_2 hL _ _ _ fun i _ => wittVectorSucc hL (hvar i) _)) ?_
    simpa [Finsupp.sum] using le_totalDegree hd
  rw [add_comm]
  exact lenInProof hL (by exact_mod_cast (hL p K n (Option ι) S w).2.2.2.1 none) hA

theorem depRestrictSupportMono {p : ℕ} [Fact p.Prime] {m : ℕ} {K σ ν : Type} [Field K] [Fintype ν]
    [DecidableEq ν]
    {ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)} {θ k k' : ℕ} {Q : MatrixCoeffCarrier K (m + 1) (σ ⊕ ν)}
    (h : AevalIdentityMatrixDependent_2 p m ρ θ k Q) (hk : k ≤ k') : AevalIdentityMatrixDependent_2 p m ρ θ k' Q := by
  obtain ⟨E, hE, hQ⟩ := h
  have hd : ∀ {ι : Type} (dep : ι → ℕ), submoduleDep p dep K 1 (k : ℝ) ≤ submoduleDep p dep K 1 (k' : ℝ) := fun dep =>
    restrictSupport_mono K (Set.ofPred_subset_ofPred.2 fun _ ha => le_trans ha (Nat.cast_le.2 hk))
  refine ⟨E, hE.trans hk, mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ (hd _))) (hd _) hQ⟩

end CardConditionLenConditionCondition_3

open CardConditionLenConditionCondition_3 CardConditionLenConditionCondition_3.NumberFieldLogHeightCondition in
theorem factorialInProof_99 : CardConditionLenConditionCondition_3 := by
  intro hSLImpl optionEquivLeftInProof_8 spanInProof_20 naturalInProof_51 hNatural hPlainIdentity lenInProof_17 orderInProof_33 F _ _ K k L s r 𝓛 c x V A J hk hKStrictBound hs hr hK
      modelCondition_11 isIntegralInProof_181 hJImpl hFinrankIdentity
  by_contra hno
  obtain ⟨submoduleSubfield_4, hyA⟩ : ∃ n, n = 2 * L + 40 * (K + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ n, n = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * submoduleSubfield_4 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ n, n = l + 10 * K + 10 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ n, n = K * 2 ^ l * (l + 10 * K + 10) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ n, n = l + K * (10 * K + 15 + submoduleSubfield_4) + 1 := ⟨_, rfl⟩
  obtain ⟨submoduleZMod_12, hyP⟩ : ∃ n, n = K * (K * (10 * K + 15 + submoduleSubfield_4) + submoduleSubfield_4 + 5) + 3 := ⟨_, rfl⟩
  obtain ⟨hK1, uniformPoints_2, hbalanced, hTSubsetIcc, hKW, hθ, ncardInProof_5, hB, hUniformPointsHbalanced⟩ :=
      addLtCard hk hKStrictBound hs hr hK hyA hl hD hW hT hyP
  obtain ⟨constInProof_2, hgPImpl⟩ : ∃ n, n = W + 2 ^ 2 ^ L := ⟨_, rfl⟩
  obtain ⟨subalgebraInProof_8, monicInProof_33⟩ : ∃ n, n = existsLogCard (2 ^ l + 2) 2 (D + 1) := ⟨_, rfl⟩
  obtain ⟨G2, hG2Impl⟩ : ∃ n, n = existsLogCard 0 2 constInProof_2 := ⟨_, rfl⟩
  have hSubalgebraIdentity_12 : subalgebraInProof_8 ≤ (2 ^ l + 2 + (D + 1) + 2) ^ (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) :=
      monicInProof_33 ▸ (optionEquivLeftInProof_8 _).2.1 _ _
  have hFinrankEqBy_3 : G2 ≤ (0 + (W + 2 ^ 2 ^ L) + 2) ^ (0 + 11) ^ (2 * 9 ^ 2) :=
      hG2Impl ▸ hgPImpl ▸ (optionEquivLeftInProof_8 _).2.1 _ _
  obtain ⟨mvPolynomialInl, hSubmoduleSubfieldIdentity_2⟩ : ∃ n, n = s + r + D + W + T + subalgebraInProof_8 + G2 + (W + 2) ^ (4 * K) + 2 ^ 2 ^ L :=
      ⟨_, rfl⟩
  obtain ⟨maxInProof_7, hMaxEqAdd⟩ : ∃ n, n = (mvPolynomialInl + 2) ^ 20 + 10 * (K + 1) * (2 ^ 2 ^ L + 1) * W + 2 ^ l + 2 ^ l :=
      ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ n, n = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1) :=
          ⟨_, rfl⟩
  obtain ⟨equivFinInProof, constantHImpl⟩ : ∃ n, n = (maxInProof_7 + 2) ^ 100 + Y := ⟨_, rfl⟩
  obtain ⟨hTop, hYLeMax⟩ := towerImpl hk hKStrictBound hs hr hK hyA hl hD hW hSubalgebraIdentity_12 hFinrankEqBy_3 (hT ▸ hSubmoduleSubfieldIdentity_2) hMaxEqAdd hY constantHImpl
  have hXC : mvPolynomialInl + 2 ≤ maxInProof_7 := by
    have := Nat.le_self_pow (by norm_num : (20 : ℕ) ≠ 0) (mvPolynomialInl + 2); rw [hMaxEqAdd]; omega
  have hCF : maxInProof_7 + 2 ≤ equivFinInProof := by
    have := Nat.le_self_pow (by norm_num : (100 : ℕ) ≠ 0) (maxInProof_7 + 2); rw [constantHImpl]; omega
  have hEquivFinIdentity_3 : equivFinInProof + 2 ≤ 2 ^ 2 ^ factorialInProof_16 K k L s :=
    (Nat.le_self_pow (pow_ne_zero _ (by norm_num)) _).trans hTop
  have hLen_3 : G2 ≤ mvPolynomialInl := by rw [hSubmoduleSubfieldIdentity_2]; omega
  have logInProof_160 : 2 ^ 2 ^ L ≤ mvPolynomialInl := by rw [hSubmoduleSubfieldIdentity_2]; omega
  have hDivNonnegIdentity_4 : ∀ y : F, 0 ≤ ht y := fun y =>
      div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have carrierInProof_15 : 0 ≤ heightImpl c := add_nonneg zero_le_one (Finset.sum_nonneg fun g _ => hDivNonnegIdentity_4 _)
  have hfe : 1 ≤ cfInProof_2 F := (hSLImpl F).1 ▸ ((hSLImpl F).2 1).1
  have hLogFinrankIdentity_3 : cfInProof_2 F ≤ logFinrank (2 ^ factorialInProof_16 K k L s) F :=
    (hSLImpl F).1 ▸ ((hSLImpl F).2 1).2.2 _ Nat.one_le_two_pow
  have hJ0Impl : 0 ≤ J := le_trans (by have := ((hSLImpl F).2 (2 ^ factorialInProof_16 K k L s)).1; positivity) hJImpl

  have hNormEqLtOfLeOfLt_3 : 0 < 2 ^ 2 ^ L := by positivity
  have hExpIdentity_7 : 0 < 2 ^ l := by positivity
  have hHeightEqBy_2 : ((existsLogCard 0 2 constInProof_2 : ℕ) : ℝ) * (heightImpl c + cfInProof_2 F) ≤ J := by
    refine le_trans ?_ hJImpl
    rw [← hG2Impl]
    have : (G2 : ℝ) ≤ ((2 ^ 2 ^ factorialInProof_16 K k L s : ℕ) : ℝ) := by exact_mod_cast (by omega : G2 ≤ _)
    gcongr
  obtain ⟨e, he, hLen_8⟩ := hNatural (2 ^ l) D
  obtain ⟨φ, hφ, P, hSubmoduleSubfieldSubmoduleZMod, hquotInProof_2, hTraceMatrixIdentity⟩ :=
      lenInProof_17 F K k s r D W T (r * (l - submoduleSubfield_4 - 4)) submoduleZMod_12 constInProof_2 𝓛 c x V A J hk hs hK hbalanced
    hTSubsetIcc hKW hθ ncardInProof_5 (hgPImpl ▸ Nat.le_add_right _ _)
            (boundedDegree_42 modelCondition_11 (hgPImpl ▸ Nat.le_add_left _ _)) isIntegralInProof_181 hHeightEqBy_2 hFinrankIdentity hno
  rw [← hG2Impl] at hquotInProof_2
  obtain ⟨z₀, a₀, b₀, hzx, hElimIdentity_2, hunits, hHunitsHorder, hrel, hinf, hfin, horder⟩ := hTraceMatrixIdentity e
  replace he : e ≤ subalgebraInProof_8 := by rw [monicInProof_33]; exact he
  obtain ⟨ι, hι, 𝒜, hCardEqHbound, h𝒜, hcl1, hcl2⟩ := hPlainIdentity s r D W T (r * (l - submoduleSubfield_4 - 4)) e G2 mvPolynomialInl φ P 𝓛
    (lenInProof_9 hquotInProof_2 hLen_3) (boundedDegree_42 modelCondition_11 logInProof_160) (by rw [hSubmoduleSubfieldIdentity_2]; omega)
  obtain ⟨len, hlen, evalEqZero_3, hfam, hLenSubmoduleSubfield⟩ := hLen_8 s r W T (r * (l - submoduleSubfield_4 - 4)) (2 ^ l) G2 maxInProof_7 φ P
    (lenInProof_9 hquotInProof_2 (by omega)) hbalanced hB (by
      beta_reduce; rw [← monicInProof_33]; have := Nat.le_self_pow (by norm_num : (20 : ℕ) ≠ 0) (mvPolynomialInl + 2); omega)

  have hTotalDegreeIdentity_11 : ∀ {R : Type} [CommRing R] (c' : 𝓛.γ → R) (i : Fin r),
      (subst c' (𝓛.ρ i)).totalDegree ≤ 2 ^ 2 ^ L :=
    fun c' i => (totalDegreeBound_2 c' _).trans (modelCondition_11.2.2 i).1
  have hCA : ∀ (p : ℕ) [Fact p.Prime], equivFinInProof < p → ∀ c', 𝒜.SubfieldWittVectorCondition_2 p (2 ^ l + 1) equivFinInProof len evalEqZero_3 c' := by
    intro p _ hp c' S _ _ RowSubmoduleCondition E
    dsimp only
    intro hE
    have hPowLeJ_6 : maxInProof_7 < p := by omega
    obtain ⟨z, hLen_12, hLen_9, hLen_10, hLen_11, hLatticeEqHL, hNormIdentity_2⟩ :=
      hcl1 (WittVector p S) (fun g => WittVector.map (algebraMap (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) S)
          (c' g)) RowSubmoduleCondition E hE
    obtain ⟨Q, hQa, comapAlgebraMap_11, hNatDegreeLeN_2⟩ := naturalInProof_51 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (Fin s) (Fin r)
        (fun i => subst c' (𝓛.ρ i)) K (2 ^ L)
      l submoduleSubfield_4 (2 ^ l) (by simpa using hr) (by simpa using hK) (fun i => hTotalDegreeIdentity_11 c' i)
          (by omega) le_rfl uniformPoints_2 hUniformPointsHbalanced
    rw [Fintype.card_fin, ← hW] at hQa comapAlgebraMap_11
    rw [← hD] at hQa
    have argumentInProof : T - 1 = l + K * (10 * K + 15 + submoduleSubfield_4) := by omega
    have hq : ∀ a, (∃ A : MvPolynomial (𝓛.γ ⊕ ι) ℤ, A.totalDegree ≤ (mvPolynomialInl + 2) ^ 20 ∧
        a = E * derivationInProof_2 (fun g => WittVector.map (algebraMap (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) S) (c' g)) RowSubmoduleCondition A) →
        OfEquivEquivCondition p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (2 ^ l + 1) (fun o : Option ι => o.elim E RowSubmoduleCondition) (maxInProof_7 : ℝ) a := by
      rintro a ⟨A', hA', rfl⟩
      exact gcongrInProof_2 spanInProof_20 (elimGt_23 spanInProof_20 p _ _ c' RowSubmoduleCondition E A') (by omega)
    have hjeqImpl : mvPolynomialWittVector p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) z.x (matrixDependent fun i => subst c' (𝓛.ρ i)) =
        eval z.x (matrixDependent fun i => subst
            (fun g => WittVector.map (algebraMap (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) S) (c' g))
          (𝓛.ρ i)) := by
      simp only [mvPolynomialWittVector, coe_eval₂Hom, eval₂_eq_eval_map, unfoldMvPolynomialGt_2, unfoldMvPolynomialGt]
    have hc := hLenSubmoduleSubfield p hPowLeJ_6 (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) S (Option ι) (fun i => subst c' (𝓛.ρ i)) Q z
      (fun o : Option ι => o.elim E RowSubmoduleCondition) (fun i => (hTotalDegreeIdentity_11 c' i).trans (by omega)) hQa
      (depRestrictSupportMono comapAlgebraMap_11 (by omega)) (by rw [argumentInProof]; exact hNatDegreeLeN_2) hLen_12
      (lenInProof_2 (fun a ⟨h1, a', h2, h3⟩ => ⟨hq a h1, a', h2, hq a' h3⟩) hLen_9)
      (by obtain ⟨h1, a', h2, h3⟩ := hLen_10; rw [hjeqImpl]; exact ⟨hq _ h1, a', h2, hq _ h3⟩)
      (lenInProof_8 hq hLen_11) equivFinInProof (by omega)
    have e1 : evalEqZero_4 (fun i => (subst c' (𝓛.ρ i)).map
        (WittVector.map (algebraMap (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) S))) z =
        fun i => derivationInProof_2 (fun g => WittVector.map (algebraMap (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) S) (c' g)) RowSubmoduleCondition
            (𝒜.ρ i) := by
      funext i; simp only [unfoldMvPolynomialGt]; exact hNormIdentity_2 i
    have hAddBound_15 := fun j f => (hLatticeEqHL j f).1
    have hBBound_7 : ∀ j f, P.evalIdentity_2 z j f = fun i =>
        E * derivationInProof_2 (fun g => WittVector.map (algebraMap (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) S) (c' g)) RowSubmoduleCondition
            (𝒜.z j f i) :=
      fun j f => funext (hLatticeEqHL j f).2
    rw [e1] at hc
    simp only [hAddBound_15, hBBound_7] at hc
    simpa only [add_tsub_cancel_right] using hc

  rw [← hG2Impl] at hElimIdentity_2 hHunitsHorder
  obtain ⟨t, cardLeOfAddLeRight, hD0, hBGtIdentity, hMaximalIdealEqIdeal⟩ := hcl2 F c z₀ (fun a => ht a ≤ (G2 : ℝ) * J) hElimIdentity_2 hunits
    (by rw [hzx]; simpa [MvPolynomial.coe_aeval_eq_eval] using isIntegralInProof_181.hAevalNeZero) hHunitsHorder
  have hInfinitePlaceIdentity_8 : 2 ^ l + 1 + len + card ι + card (Fin r × Option (Fin s)) +
      card (Option (Fin (s + 1))) * (card φ + 1) * (card (LeadCarrier s r) + 1) ≤ Y := by
    have := lenLeY hK hY hlen hCardEqHbound hSubmoduleSubfieldSubmoduleZMod (cardBound_49 (s := s) (r := r) hK)
    simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin] using this
  have errInProof_15 : (G2 : ℝ) ≤ equivFinInProof := by exact_mod_cast (by omega : G2 ≤ equivFinInProof)
  refine orderInProof_33 𝓛.γ ι (LeadCarrier s r) φ (Option (Fin (s + 1))) (Fin r × Option (Fin s)) 𝒜
      (2 ^ l + 1) len Y equivFinInProof evalEqZero_3
    (Nat.succ_pos _) hInfinitePlaceIdentity_8 (by omega) (by have := modelCondition_11.1; omega)
        (boundedDegree_60 h𝒜 (by omega)) hCA F J c t
    (fun _ => a₀) (fun _ => b₀) ?_ (fun i =>
        (cardLeOfAddLeRight i).trans (mul_le_mul_of_nonneg_right errInProof_15 hJ0Impl)) hD0 ?_
    (fun i => (hMaximalIdealEqIdeal i).trans (hrel i)) ?_ ?_ ?_
  · have h1 : ((equivFinInProof : ℝ) + 2) ^ ((Y + 2) ^ 10 ^ 20) ≤ ((2 ^ 2 ^ factorialInProof_16 K k L s : ℕ) : ℝ) := by
      exact_mod_cast hTop
    have h2 := ((hSLImpl F).2 _).2.2 _ hYLeMax
    refine le_trans ?_ hJImpl
    have h3 : 0 ≤ heightImpl c + logFinrank ((Y + 2) ^ 10 ^ 20) F :=
        add_nonneg carrierInProof_15 (by linarith [((hSLImpl F).2 ((Y + 2) ^ 10 ^ 20)).1])
    exact (mul_le_mul_of_nonneg_right h1 h3).trans (by gcongr)
  · intro j f h
    have := (hBGtIdentity j f).1
    rw [h, zero_div] at this
    exact valueNeZero_159 hElimIdentity_2 hunits j f this.symm
  · intro j w i; rw [(hBGtIdentity j _).2 i]; exact hinf j w i
  · intro j w i; rw [(hBGtIdentity j _).2 i]; exact hfin j w i
  · intro i _
    have hfunImpl : (fun f => derivationInProof_2 c t (𝒜.β (evalEqZero_3 i) f) / derivationInProof_2 c t 𝒜.D) = z₀.β (evalEqZero_3 i) :=
        funext fun f => (hBGtIdentity _ f).1
    rw [hfunImpl]
    exact horder (evalEqZero_3 i) fun j' h => hfam i j' h

end Arithmetic.FixedDegree

end

namespace Arithmetic.FixedDegree
open Arithmetic.V.GrowthSteps

private lemma mLtPow (m : ℕ) : m < 2 ^ 2 ^ m :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)

private lemma addLePow_53 (g d b X : ℕ) (hg : g ≤ (d + b + 2) ^ X) (hb : d + 2 ≤ b)
    (hX : 1 ≤ X) : g + 2 ≤ (4 * b) ^ X := by
  have h1 : (d + b + 2) ^ X ≤ (2 * b) ^ X := Nat.pow_le_pow_left (by omega) X
  have h2 : 2 ≤ (2 * b) ^ X :=
    calc 2 ≤ (2 * b) ^ 1 := by rw [pow_one]; omega
      _ ≤ (2 * b) ^ X := Nat.pow_le_pow_right (by omega) hX
  have h3 : 2 ≤ 2 ^ X :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) hX
  have h4 : (4 * b) ^ X = 2 ^ X * (2 * b) ^ X := by rw [← mul_pow]; ring_nf
  rw [h4]
  nlinarith

private lemma logBound_6 (m d k : ℕ) (hm : 1 ≤ m) :
    (2 ^ m + 2) * ((d + 11) ^ k * (d + 3)) ≤ 2 ^ (m + (k + 2) * (d + 11)) := by
  have e1 : 2 ^ m + 2 ≤ 2 ^ (m + 1) := by
    have : 2 ≤ 2 ^ m :=
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    rw [pow_succ]; omega
  have e2 : (d + 11) ^ k ≤ 2 ^ (k * (d + 11)) :=
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans_eq (pow_mul' 2 k (d + 11)).symm
  have e3Impl : d + 3 ≤ 2 ^ (d + 11) :=
    le_trans (by omega) (Nat.lt_two_pow_self (n := d + 11)).le
  calc (2 ^ m + 2) * ((d + 11) ^ k * (d + 3))
      ≤ 2 ^ (m + 1) * (2 ^ (k * (d + 11)) * 2 ^ (d + 11)) :=
        Nat.mul_le_mul e1 (Nat.mul_le_mul e2 e3Impl)
    _ = 2 ^ (m + 1 + k * (d + 11) + (d + 11)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
    _ ≤ 2 ^ (m + (k + 2) * (d + 11)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private lemma powBoundInProof_566 (hF : MonotoneConditionCondition) (d L : ℕ) :
    arithmeticFixedDegree_5 d L ≤ (d + 2 ^ 2 ^ (L + 8 * (d + 3)) + 2) ^ ((d + 11) ^ 1458) := by
  have h := (hF d).2.1 (9 ^ 3) (2 ^ 2 ^ (L + 8 * (d + 3)))
  rw [show 2 * 9 ^ 3 = 1458 by norm_num] at h
  exact h

theorem leTransOneLePow_2 : ArithmeticFixedDegreeCondition_33 := by
  intro hF d L
  have hB : d + 2 ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) :=
    le_trans (by omega) (mLtPow (L + 8 * (d + 3))).le
  have hX : ∀ k, 1 ≤ (d + 11) ^ k := fun k => Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1 := addLePow_53 _ _ _ _ (powBoundInProof_566 hF d L) hB (hX 1458)
  have h4 : 4 * 2 ^ 2 ^ (L + 8 * (d + 3)) = 2 ^ (2 ^ (L + 8 * (d + 3)) + 2) := by
    rw [pow_add]; ring
  have hMatrixBound : L + 8 * (d + 3) + (1458 + 2) * (d + 11) = L + arithmeticFixedDegree_3 d := by
    simp only [arithmeticFixedDegree_3]; omega
  calc (arithmeticFixedDegree_5 d L + 2) ^ (d + 3)
      ≤ ((4 * 2 ^ 2 ^ (L + 8 * (d + 3))) ^ ((d + 11) ^ 1458)) ^ (d + 3) :=
        Nat.pow_le_pow_left h1 _
    _ = 2 ^ ((2 ^ (L + 8 * (d + 3)) + 2) * ((d + 11) ^ 1458 * (d + 3))) := by
        rw [h4, ← pow_mul, ← pow_mul]
    _ ≤ 2 ^ 2 ^ (L + 8 * (d + 3) + (1458 + 2) * (d + 11)) :=
        Nat.pow_le_pow_right (by norm_num) (logBound_6 _ d 1458 (by omega))
    _ = 2 ^ 2 ^ (L + arithmeticFixedDegree_3 d) := by rw [hMatrixBound]

end Arithmetic.FixedDegree

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.AllDegreesForm.UniformVojtaSteps Arithmetic.RelativeForm
open AbcStatement (ht)

namespace ArithmeticFixedDegreeCondition_4

private theorem valueNonneg_2 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem heightNonneg {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ heightImpl c := by
  unfold heightImpl
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => valueNonneg_2 (c j)]

private theorem powBoundInProof_695 (g d : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    h + ((g : ℝ) + 1) ^ d * (g * h) ≤ (((g + 1) ^ (d + 1) : ℕ) : ℝ) * h := by
  have h1 : (1 : ℝ) ≤ ((g : ℝ) + 1) ^ d :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  push_cast
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right h1 hh]

private theorem powBoundInProof_645 (hlev : ArithmeticFixedDegreeCondition_8) (d L : ℕ) : 2 ^ 2 ^ L ≤ arithmeticFixedDegree_5 d L :=
  (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))).trans
    (hlev d _)

end ArithmeticFixedDegreeCondition_4

open ArithmeticFixedDegreeCondition_4 in
theorem hnextHdown : ArithmeticFixedDegreeCondition_4 := by
  intro _ hnext hdownImpl hlev hHsizeIdentity hmono k F _ _ _ _ _ d n L s x₀ 𝓛 c hd h0 h1 hs hsize ofPowerSeriesInProof hL
      hexc hFieldTermLeMul
  have hrel : MvPolynomialAevalCondition_2 (arithmeticFixedDegree_5 d L) (arithmeticFixedDegree_5 d L * heightImpl c)
      (lmulCharpoly k d x₀ ∘ 𝓛.e) :=
    hdownImpl k F d n L x₀ 𝓛 c hd h0 h1 hsize ofPowerSeriesInProof (by omega) hL hexc hFieldTermLeMul
  obtain ⟨renameInProof_8, c', hsz', hst', hs', hFinrankIdentity⟩ :=
    hnext k d _ 𝓛 c _ _ (hmono _ _ 𝓛 _ _ (powBoundInProof_645 hlev d L) hsize) ofPowerSeriesInProof hrel
  refine ⟨renameInProof_8, c', by omega, hmono _ _ renameInProof_8 _ _ (hHsizeIdentity d L) hsz', hst', ?_⟩
  exact hFinrankIdentity.trans (powBoundInProof_695 _ d (heightNonneg c))

end Arithmetic.FixedDegree

end
