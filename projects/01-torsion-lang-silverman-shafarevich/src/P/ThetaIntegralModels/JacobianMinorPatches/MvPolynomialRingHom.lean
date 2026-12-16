module
public import P.ThetaIntegralModels.ThetaFunctionCharts.ToSubmoduleIffAlgebraMap
public import P.ThetaIntegralModels.UniformCechExactness.LinearOrderIsEmptyCondition
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.Algebra.Polynomial.Laurent

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial Arithmetic.CharZeroOpensCondition TensorProduct

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem aevalEqAlgebraMap_3 {S : Type} [CommRing S] [Algebra B S] {G : MvPolynomial ι B}
    {n : ℕ} (hG : G.IsHomogeneous n) (r : S) (x : ι → S) :
    aeval (fun a => r * x a) G = r ^ n * aeval x G := by
  classical
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, hG.degree_eq_sum_deg_support hd]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

def awayMvPolynomial_2 (y : ι → K) (c a : ι) : chartImpl B y c := ⟨y a / y c, chartMembership y a c⟩

theorem aevalInProof_21 {y : ι → K} (c : ι) {G : MvPolynomial ι B} {n : ℕ} (hG : G.IsHomogeneous n) :
    ((aeval (awayMvPolynomial_2 (B := B) y c) G : chartImpl B y c) : K) = (y c)⁻¹ ^ n * aeval y G := by
  have h := MvPolynomial.comp_aeval_apply (f := awayMvPolynomial_2 (B := B) y c) (chartImpl B y c).val G
  simp only [Subalgebra.coe_val] at h
  rw [h, ← aevalEqAlgebraMap_3 hG]
  congr 2
  funext a
  simp [awayMvPolynomial_2, div_eq_inv_mul]

def mvPolynomialLaurentPolynomial (y : ι → K) (c : ι) : MvPolynomial ι B →ₐ[B] LaurentPolynomial (chartImpl B y c) :=
  aeval fun a => LaurentPolynomial.C (awayMvPolynomial_2 y c a) * LaurentPolynomial.T 1

theorem laurentPolynomialIdentity_3 {y : ι → K} (c : ι) {G : MvPolynomial ι B} {n : ℕ} (hG : G.IsHomogeneous n) :
    mvPolynomialLaurentPolynomial y c G = LaurentPolynomial.T n * LaurentPolynomial.C (aeval (awayMvPolynomial_2 (B := B) y c) G) := by
  have h : (fun a => LaurentPolynomial.C (awayMvPolynomial_2 (B := B) y c a) * LaurentPolynomial.T 1) =
      fun a => LaurentPolynomial.T 1 * algebraMap (chartImpl B y c) (LaurentPolynomial (chartImpl B y c))
        (awayMvPolynomial_2 y c a) := by
    funext a
    rw [mul_comm, LaurentPolynomial.C_eq_algebraMap]
  rw [mvPolynomialLaurentPolynomial, h, aevalEqAlgebraMap_3 hG, LaurentPolynomial.T_pow, mul_one,
    show (fun a => algebraMap (chartImpl B y c) (LaurentPolynomial (chartImpl B y c)) (awayMvPolynomial_2 y c a)) =
      algebraMap (chartImpl B y c) (LaurentPolynomial (chartImpl B y c)) ∘ awayMvPolynomial_2 y c from rfl,
    aeval_algebraMap_apply, LaurentPolynomial.C_eq_algebraMap]

theorem ringHomMemKer_3 {y : ι → K} (hg : MvPolynomialAevalCondition_11 B y) (c : ι) {G : MvPolynomial ι B}
    (hG : G ∈ RingHom.ker (aeval (R := B) y)) : mvPolynomialLaurentPolynomial y c G = 0 := by
  rw [RingHom.mem_ker] at hG
  rw [← sum_homogeneousComponent G, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [laurentPolynomialIdentity_3 c (homogeneousComponent_isHomogeneous n G)]
  have h0 : aeval (awayMvPolynomial_2 (B := B) y c) (homogeneousComponent n G) = 0 := by
    apply Subtype.ext
    rw [aevalInProof_21 c (homogeneousComponent_isHomogeneous n G), hg G hG n, mul_zero]
    rfl
  rw [h0, map_zero, mul_zero]

theorem laurentPolynomialEqAeval {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι) (G : MvPolynomial ι B) :
    LaurentPolynomial.eval₂ (chartImpl B y c).val.toRingHom (Units.mk0 (y c) (hy c)) (mvPolynomialLaurentPolynomial y c G) = aeval y G := by
  have h : (LaurentPolynomial.eval₂ (chartImpl B y c).val.toRingHom (Units.mk0 (y c) (hy c))).comp
      (mvPolynomialLaurentPolynomial y c).toRingHom = (aeval (R := B) y).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun b => ?_) fun a => ?_
    · simp [mvPolynomialLaurentPolynomial, LaurentPolynomial.algebraMap_apply, LaurentPolynomial.eval₂_C]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mvPolynomialLaurentPolynomial,
        aeval_X, LaurentPolynomial.eval₂_C_mul_T, zpow_one, Units.val_mk0]
      simp [awayMvPolynomial_2, div_mul_cancel₀ _ (hy c)]
  exact congrArg (fun f => f G) h

def mvPolynomialRingHom_2 {y : ι → K} (hg : MvPolynomialAevalCondition_11 B y) (c : ι) :
    MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y) →ₐ[B] LaurentPolynomial (chartImpl B y c) :=
  Ideal.Quotient.liftₐ _ (mvPolynomialLaurentPolynomial y c) fun _ hG => ringHomMemKer_3 hg c hG

theorem idealIdentity_113 {y : ι → K} (hg : MvPolynomialAevalCondition_11 B y) (c : ι) (G : MvPolynomial ι B) :
    mvPolynomialRingHom_2 hg c (Ideal.Quotient.mk _ G) = mvPolynomialLaurentPolynomial y c G := rfl

theorem injectiveInProof_168 {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : MvPolynomialAevalCondition_11 B y) (c : ι) :
    Function.Injective (mvPolynomialRingHom_2 hg c) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [idealIdentity_113] at ha
  rw [Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker, ← laurentPolynomialEqAeval hy c, ha, map_zero]

theorem letIInProof_68 {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : MvPolynomialAevalCondition_11 B y) (c : ι) :
    letI := (mvPolynomialRingHom_2 hg c).toRingHom.toAlgebra
    IsLocalization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c))
      (LaurentPolynomial (chartImpl B y c)) := by
  let := (mvPolynomialRingHom_2 hg c).toRingHom.toAlgebra
  have hX : algebraMap _ (LaurentPolynomial (chartImpl B y c)) (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c)) =
      LaurentPolynomial.T 1 := by
    change mvPolynomialLaurentPolynomial y c (X c) = _
    have h1 : awayMvPolynomial_2 (B := B) y c c = 1 := Subtype.ext (div_self (hy c))
    rw [mvPolynomialLaurentPolynomial, aeval_X, h1, map_one, one_mul]
  refine (isLocalization_iff _ _).2 ⟨?_, fun z => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
  · rintro ⟨_, k, rfl⟩
    rw [map_pow, hX]
    exact (LaurentPolynomial.isUnit_T 1).pow k
  · induction z using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨⟨a, s⟩, hs⟩ := hp
      obtain ⟨⟨a', s'⟩, hs'⟩ := hq
      refine ⟨⟨a * s' + a' * s, s * s'⟩, ?_⟩
      simp only [Submonoid.coe_mul, map_mul, map_add] at hs hs' ⊢
      rw [← hs, ← hs']
      ring
    | C_mul_T n t =>
      obtain ⟨N, hN⟩ := powMemIteratedPreimage_2 hy t.2
      obtain ⟨G, hG, evalRingHomInProof_6⟩ := degreeEqTwist.1 (hN (N + n.toNat) (by omega))
      refine ⟨⟨Ideal.Quotient.mk _ G, ⟨_, ((N + n.toNat : ℕ) - n).toNat, rfl⟩⟩, ?_⟩
      change _ * algebraMap _ _ (_ ^ _) = mvPolynomialLaurentPolynomial y c G
      rw [map_pow, hX, LaurentPolynomial.T_pow, mul_one, laurentPolynomialIdentity_3 c hG]
      have ht : aeval (awayMvPolynomial_2 (B := B) y c) G = t := by
        apply Subtype.ext
        rw [aevalInProof_21 c hG, evalRingHomInProof_6, mul_comm, mul_assoc, inv_pow,
          mul_inv_cancel₀ (pow_ne_zero _ (hy c)), mul_one]
      rw [ht, mul_assoc, ← LaurentPolynomial.T_add, mul_comm]
      congr 2
      omega
  · rw [injectiveInProof_168 hy hg c hab]

theorem flatLocalization {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : MvPolynomialAevalCondition_11 B y) (c : ι)
    (hs : Algebra.Smooth B (chartImpl B y c)) :
    Module.Flat B (Localization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c))) := by
  classical
  let := (mvPolynomialRingHom_2 hg c).toRingHom.toAlgebra
  have := letIInProof_68 hy hg c
  have : IsScalarTower B (MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y))
      (LaurentPolynomial (chartImpl B y c)) :=
    IsScalarTower.of_algebraMap_eq fun r => ((mvPolynomialRingHom_2 hg c).commutes r).symm
  have : Module.Flat B (LaurentPolynomial (chartImpl B y c)) :=
    Module.Flat.of_linearEquiv ((AddMonoidAlgebra.coeffLinearEquiv B).trans (finsuppLequivDFinsupp B))
  exact Module.Flat.of_linearEquiv ((IsLocalization.algEquiv
    (Submonoid.powers (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c)))
    (Localization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c)))
    (LaurentPolynomial (chartImpl B y c))).restrictScalars B).toLinearEquiv


theorem ringHomBound_4 (h : UniformCechExactness.IsNoetherianRingLinearOrderCondition) [IsNoetherianRing B] [Fintype ι] [LinearOrder ι]
    {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : MvPolynomialAevalCondition_11 B y) (hs : ∀ c, Algebra.Smooth B (chartImpl B y c)) :
    ∃ n₀ : ℕ, ∀ (B' : Type) [CommRing B'] [Algebra B B'] (q m : ℕ), n₀ ≤ m →
      UniformCechExactness.CardFilterCardCondition (UniformCechExactness.endMvPolynomial (RingHom.ker (aeval (R := B) y)) (Unit →₀ B'))
      (UniformCechExactness.submoduleMvPolynomial_3 (RingHom.ker (aeval (R := B) y)) (Unit →₀ B')) q m := by
  obtain ⟨n₀, hn₀⟩ := h B ι (RingHom.ker (aeval (R := B) y))
    (fun G hG m => by
      rw [RingHom.mem_ker] at hG ⊢
      exact hg G hG m)
    fun c => flatLocalization hy hg c (hs c)
  exact ⟨n₀, fun B' _ _ q m hm => hn₀ B' Unit q m hm⟩

abbrev submoduleInProof_565 (y : ι → K) : Submodule B K := LinearMap.range (aeval (R := B) y).toLinearMap

theorem iteratedPreimageLeSubmodule (y : ι → K) (m : ℕ) : iteratedPreimage B y m ≤ submoduleInProof_565 (B := B) y := by
  intro s hs
  obtain ⟨G, -, rfl⟩ := degreeEqTwist.1 hs
  exact ⟨G, rfl⟩

theorem aevalMemIteratedPreimage {y : ι → K} (I : Ideal B) {H : MvPolynomial ι B} {m : ℕ}
    (hH : H.IsHomogeneous m) (hI : ∀ d, H.coeff d ∈ I) : aeval y H ∈ I • iteratedPreimage B y m := by
  classical
  rw [H.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have h : monomial d (H.coeff d) = H.coeff d • monomial d (1 : B) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul]
  refine Submodule.smul_mem_smul (hI d) (degreeEqTwist.2 ⟨_, isHomogeneous_monomial _ ?_, rfl⟩)
  rw [Finsupp.degree_eq_weight_one]
  exact hH (mem_support_iff.mp hd)

theorem mvPolynomialCoeff_20 {y : ι → K} (I : Ideal B) {v : K}
    (hvImpl : v ∈ I • submoduleInProof_565 (B := B) y) : ∃ H : MvPolynomial ι B, (∀ d, H.coeff d ∈ I) ∧ aeval y H = v := by
  refine Submodule.smul_induction_on hvImpl (fun r hr s hs => ?_) (fun x z hx hz => ?_)
  · obtain ⟨H, rfl⟩ := hs
    refine ⟨C r * H, fun d => ?_, ?_⟩
    · rw [coeff_C_mul]
      exact I.mul_mem_right _ hr
    · rw [map_mul, aeval_C, Algebra.smul_def]
      rfl
  · obtain ⟨H, hH, rfl⟩ := hx
    obtain ⟨H', hHImpl, rfl⟩ := hz
    exact ⟨H + H', fun d => by simpa using I.add_mem (hH d) (hHImpl d), map_add _ _ _⟩

theorem aevalIteratedPreimage {y : ι → K} (hg : MvPolynomialAevalCondition_11 B y) (I : Ideal B)
    {G : MvPolynomial ι B} {m : ℕ} (hG : G.IsHomogeneous m) (hvImpl : aeval y G ∈ I • submoduleInProof_565 (B := B) y) :
    aeval y G ∈ I • iteratedPreimage B y m := by
  classical
  obtain ⟨H, hH, hHG⟩ := mvPolynomialCoeff_20 I hvImpl
  have h0 := hg (G - H) (by rw [map_sub, hHG, sub_self]) m
  rw [map_sub, homogeneousComponent_eq_self hG, map_sub, sub_eq_zero] at h0
  rw [h0]
  refine aevalMemIteratedPreimage I (homogeneousComponent_isHomogeneous m H) fun d => ?_
  rw [coeff_homogeneousComponent]
  split_ifs
  · exact hH d
  · exact I.zero_mem

theorem mulMemIteratedPreimage_3 {y : ι → K} (I : Ideal B) {m n : ℕ} {s w : K} (hs : s ∈ iteratedPreimage B y n)
    (hw : w ∈ I • iteratedPreimage B y m) : s * w ∈ I • iteratedPreimage B y (n + m) := by
  refine Submodule.smul_induction_on hw (fun r hr u hu => ?_) (fun x z hx hz => ?_)
  · rw [mul_smul_comm]
    exact Submodule.smul_mem_smul hr (mulMemIteratedPreimage_2 hs hu)
  · rw [mul_add]
    exact add_mem hx hz

theorem powMemChart_6 {y : ι → K} (I : Ideal B) {n : ℕ} {w : K} (hw : w ∈ I • iteratedPreimage B y n) (c : ι) :
    w / y c ^ n ∈ I • (chartImpl B y c).toSubmodule := by
  refine Submodule.smul_induction_on hw (fun r hr u hu => ?_) (fun x z hx hz => ?_)
  · rw [smul_div_assoc]
    exact Submodule.smul_mem_smul hr (aevalMemChart hu c)
  · rw [add_div]
    exact add_mem hx hz

section laurentPolynomial_4

variable (y : ι → K) (I : Ideal B)

def mvPolynomialRingHom : MvPolynomial ι B →ₗ[B]
    (MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y)) ⊗[B] (Unit →₀ B ⧸ I) :=
  (TensorProduct.mk B _ (Unit →₀ B ⧸ I)).flip (Finsupp.single () 1) ∘ₗ
    (Ideal.Quotient.mkₐ B (RingHom.ker (aeval (R := B) y))).toLinearMap

theorem idealIdentity_127 (G : MvPolynomial ι B) :
    mvPolynomialRingHom y I G = Ideal.Quotient.mk _ G ⊗ₜ Finsupp.single () 1 := rfl

theorem mulIdentity_1340 (c : ι) (G : MvPolynomial ι B) :
    UniformCechExactness.endMvPolynomial _ _ c (mvPolynomialRingHom y I G) = mvPolynomialRingHom y I (X c * G) := by
  simp [UniformCechExactness.endMvPolynomial, idealIdentity_127]

theorem powIdentity_876 (c : ι) (k : ℕ) (G : MvPolynomial ι B) :
    (UniformCechExactness.endMvPolynomial _ _ c ^ k) (mvPolynomialRingHom y I G) = mvPolynomialRingHom y I (X c ^ k * G) := by
  induction k generalizing G with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, mulIdentity_1340, ih, pow_succ, mul_assoc]

theorem prodIdentity_195 (l : List ι) (G : MvPolynomial ι B) :
    (l.map (UniformCechExactness.endMvPolynomial _ _)).prod (mvPolynomialRingHom y I G) = mvPolynomialRingHom y I ((l.map X).prod * G) := by
  induction l generalizing G with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, mulIdentity_1340,
      List.map_cons, List.prod_cons, mul_assoc]

theorem prodIdentity_164 [LinearOrder ι] (J : Finset ι) (G : MvPolynomial ι B) :
    UniformCechExactness.endInProof_7 (UniformCechExactness.endMvPolynomial _ _) J (mvPolynomialRingHom y I G) =
      mvPolynomialRingHom y I ((∏ j ∈ J, X j) * G) := by
  have hJImpl : ((J.sort (· ≤ ·)).map X).prod = ∏ j ∈ J, (X j : MvPolynomial ι B) :=
    ((Finset.sort_perm_toList J _).map X).prod_eq.trans (Finset.prod_map_toList J X)
  rw [UniformCechExactness.endInProof_7, prodIdentity_195, hJImpl]

theorem powEqProd [LinearOrder ι] (J : Finset ι) (k : ℕ) (G : MvPolynomial ι B) :
    (UniformCechExactness.endInProof_7 (UniformCechExactness.endMvPolynomial _ _) J ^ k) (mvPolynomialRingHom y I G) =
      mvPolynomialRingHom y I ((∏ j ∈ J, X j) ^ k * G) := by
  induction k generalizing G with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, prodIdentity_164, ih, pow_succ, mul_assoc]

theorem aevalIff_74 (G : MvPolynomial ι B) :
    mvPolynomialRingHom y I G = 0 ↔ aeval y G ∈ I • submoduleInProof_565 (B := B) y := by
  let A := MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y)
  let u : (Unit →₀ B ⧸ I) ≃ₗ[B] B ⧸ I :=
    LinearEquiv.ofLinearMap (Finsupp.lapply ()) (Finsupp.lsingle ()) (by ext; simp) (by ext; simp)
  let e := (LinearEquiv.lTensor A u).trans (tensorQuotEquivQuotSMul A I)
  have he : e (mvPolynomialRingHom y I G) = Submodule.Quotient.mk (Ideal.Quotient.mk _ G) := by
    have h1 : u (Finsupp.single () 1) = Ideal.Quotient.mk I 1 := by simp [u]
    rw [LinearEquiv.trans_apply, idealIdentity_127, LinearEquiv.lTensor_tmul, h1, tensorQuotEquivQuotSMul_tmul_mk,
      one_smul]
  let κ := (Ideal.kerLiftAlg (aeval (R := B) y)).toLinearMap
  have hr : LinearMap.range κ = submoduleInProof_565 (B := B) y := by
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨G, rfl⟩
    · rintro _ ⟨G, rfl⟩
      exact ⟨Ideal.Quotient.mk _ G, rfl⟩
  rw [← e.map_eq_zero_iff, he, Submodule.Quotient.mk_eq_zero, ← hr, LinearMap.range_eq_map,
    ← Submodule.map_smul'']
  constructor
  · intro h
    exact Submodule.mem_map_of_mem h
  · rintro ⟨a, ha, hae⟩
    have h2 : Ideal.kerLiftAlg (aeval (R := B) y) a = Ideal.kerLiftAlg (aeval (R := B) y) (Ideal.Quotient.mk _ G) := by
      rw [Ideal.kerLiftAlg_mk]
      exact hae
    rwa [Ideal.kerLiftAlg_injective _ h2] at ha

theorem finsuppSingleMem {G : MvPolynomial ι B} {m : ℕ} (hG : G.IsHomogeneous m) :
    mvPolynomialRingHom y I G ∈ UniformCechExactness.submoduleMvPolynomial_3 _ _ m :=
  ⟨⟨G, hG⟩ ⊗ₜ Finsupp.single () 1, rfl⟩

theorem mvPolynomialIsHomogeneous_61 {m : ℕ} {z : _}
    (hz : z ∈ UniformCechExactness.submoduleMvPolynomial_3 (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I) m) :
    ∃ G : MvPolynomial ι B, G.IsHomogeneous m ∧ mvPolynomialRingHom y I G = z := by
  obtain ⟨w, rfl⟩ := hz
  induction w using TensorProduct.inductionOn with
  | tmul g p =>
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (p ())
    have hp : p = r • Finsupp.single () 1 := by
      ext
      simp [← hr, Algebra.smul_def]
    refine ⟨r • (g : MvPolynomial ι B), (homogeneousSubmodule ι B m).smul_mem r g.2, ?_⟩
    rw [hp, LinearMap.rTensor_tmul, tmul_smul, map_smul]
    rfl
  | add x z hx hz =>
    obtain ⟨G, hG, hEvalNeZero⟩ := hx
    obtain ⟨G', hG', mvPolynomialEval_42⟩ := hz
    exact ⟨G + G', hG.add hG', by rw [map_add, hEvalNeZero, mvPolynomialEval_42, map_add]⟩

end laurentPolynomial_4

theorem ringHomKer_16 [Fintype ι] [LinearOrder ι] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (hg : MvPolynomialAevalCondition_11 B y) (I : Ideal B) {m : ℕ}
    (h : UniformCechExactness.CardFilterCardCondition (UniformCechExactness.endMvPolynomial (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I))
      (UniformCechExactness.submoduleMvPolynomial_3 (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I)) 0 m) : IteratedPreimageChartCondition B y I m := by
  intro b hb hc
  obtain ⟨G, hG, rfl⟩ := degreeEqTwist.1 hb
  obtain ⟨N', b', -, hb'⟩ := h 0 (fun _ => mvPolynomialRingHom y I G)
    (fun J _ => by simpa using finsuppSingleMem y I hG) fun J hJImpl => by
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 hJImpl
      obtain ⟨N, hN⟩ := powMemIteratedPreimage_3 hy I (hc j)
      refine ⟨N, ?_⟩
      simp only [UniformCechExactness.filterCard, Finset.sum_singleton, Finset.filter_singleton, lt_irrefl, ite_false,
        Finset.card_empty, pow_zero, one_smul, Module.End.one_apply]
      rw [powEqProd, aevalIff_74, Finset.prod_singleton, map_mul, map_pow, aeval_X]
      have h1 := hN (m + N) (by omega)
      rw [pow_add, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (hy j)), mul_comm] at h1
      exact Submodule.smul_mono le_rfl (iteratedPreimageLeSubmodule y _) h1
  have h0 := hb' ∅ Finset.card_empty
  simp only [UniformCechExactness.filterCard, Finset.sum_empty] at h0
  rw [powEqProd, Finset.prod_empty, one_pow, one_mul, aevalIff_74] at h0
  exact aevalIteratedPreimage hg I hG h0

theorem powMemSubmodule_27 {y : ι → K} (hy : ∀ a, y a ≠ 0) (I : Ideal B) {m N : ℕ} {t : ι → K}
    (hcompat : ∀ c c', t c - (y c' / y c) ^ m * t c' ∈ I • (chartImpl B y c ⊔ chartImpl B y c').toSubmodule)
    (a a' : ι) :
    ∃ N', (y a * y a') ^ N' * (y a ^ N * (t a' * y a' ^ (m + N)) - y a' ^ N * (t a * y a ^ (m + N))) ∈
      I • submoduleInProof_565 (B := B) y := by
  obtain ⟨N₁, h₁⟩ := powMemChart_2 hy I (hcompat a a')
  obtain ⟨N₂, h₂⟩ := powMemIteratedPreimage_3 hy I h₁
  refine ⟨N₁ + N₂, ?_⟩
  have h₃ := Submodule.neg_mem _
    (mulMemIteratedPreimage_3 I (powMemIteratedPreimage y a' (N₂ + N)) (h₂ (N₁ + m + N₁ + N₂ + N) (by omega)))
  convert Submodule.smul_mono le_rfl (iteratedPreimageLeSubmodule y _) h₃ using 1
  have := hy a
  have := hy a'
  rw [div_pow, div_pow]
  field_simp
  ring

theorem filterCardErase [LinearOrder ι] {y : ι → K} (I : Ideal B) {N : ℕ} {G : ι → MvPolynomial ι B}
    {z : Finset ι → (MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y)) ⊗[B] (Unit →₀ B ⧸ I)}
    (hz : ∀ a, z {a} = mvPolynomialRingHom y I (G a)) {a a' : ι} (hlt : a < a') :
    UniformCechExactness.filterCard (UniformCechExactness.endMvPolynomial _ _) N z {a, a'} = mvPolynomialRingHom y I (X a ^ N * G a' - X a' ^ N * G a) := by
  have e₁ : ({a, a'} : Finset ι).erase a = {a'} := Finset.erase_insert (by simpa using hlt.ne)
  have e₂ : ({a, a'} : Finset ι).erase a' = {a} := by
    rw [Finset.pair_comm]
    exact Finset.erase_insert (by simpa using hlt.ne')
  rw [UniformCechExactness.filterCard, Finset.sum_pair hlt.ne, e₁, e₂, hz, hz, powIdentity_876,
    powIdentity_876, map_sub]
  simp [Finset.filter_insert, Finset.filter_singleton, hlt, hlt.not_gt, sub_eq_add_neg]

theorem ringHomKer_12 [Fintype ι] [LinearOrder ι] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (hg : MvPolynomialAevalCondition_11 B y) (I : Ideal B) {m : ℕ}
    (h : UniformCechExactness.CardFilterCardCondition (UniformCechExactness.endMvPolynomial (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I))
      (UniformCechExactness.submoduleMvPolynomial_3 (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I)) 1 m) : ChartToSubmoduleCondition B y I m := by
  classical
  intro t ht hcompat
  obtain ⟨N, hN⟩ : ∃ N, ∀ c, t c * y c ^ (m + N) ∈ iteratedPreimage B y (m + N) := by
    choose N hN using fun c => powMemIteratedPreimage_2 hy (ht c)
    exact ⟨∑ c, N c, fun c => hN c _ (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ c)) (Nat.le_add_left _ _))⟩
  choose G hG polynomialEval_19 using fun c => degreeEqTwist.1 (hN c)
  let z : Finset ι → _ := fun J => if J.card = 1 then mvPolynomialRingHom y I (∑ a ∈ J, G a) else 0
  have hz : ∀ a, z {a} = mvPolynomialRingHom y I (G a) := fun a => by simp [z]
  have pairInProof_27 : ∀ a a', a < a' → ∃ N', (UniformCechExactness.endInProof_7 (UniformCechExactness.endMvPolynomial _ _) {a, a'} ^ N')
      (UniformCechExactness.filterCard (UniformCechExactness.endMvPolynomial _ _) N z {a, a'}) = 0 := by
    intro a a' hlt
    obtain ⟨N', hN'⟩ := powMemSubmodule_27 (N := N) hy I hcompat a a'
    refine ⟨N', ?_⟩
    rw [filterCardErase I hz hlt, powEqProd, aevalIff_74]
    simpa [Finset.prod_pair hlt.ne, polynomialEval_19] using hN'
  obtain ⟨N', b', hVarsX_3, hb'⟩ := h N z (fun J hJImpl => by
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hJImpl
      rw [hz, one_mul]
      exact finsuppSingleMem y I (hG a)) fun J hJImpl => by
    obtain ⟨a, a', hNeInProof, rfl⟩ := Finset.card_eq_two.1 hJImpl
    rcases hNeInProof.lt_or_gt with hlt | hlt
    · exact pairInProof_27 a a' hlt
    · rw [Finset.pair_comm]
      exact pairInProof_27 a' a hlt
  obtain ⟨G₀, hG₀, hLaurentPolynomial⟩ := mvPolynomialIsHomogeneous_61 y I
    (by simpa using hVarsX_3 ∅ (by simp))
  refine ⟨aeval y G₀, degreeEqTwist.2 ⟨G₀, hG₀, rfl⟩, fun c => ?_⟩
  have h₁ := hb' {c} (Finset.card_singleton c)
  rw [hz, powEqProd, UniformCechExactness.filterCard, Finset.sum_singleton, Finset.erase_singleton, ← hLaurentPolynomial,
    powIdentity_876] at h₁
  simp only [Finset.filter_singleton, lt_irrefl, ite_false, Finset.card_empty, pow_zero, one_smul,
    Finset.prod_singleton] at h₁
  rw [← sub_eq_zero, ← map_sub, aevalIff_74] at h₁
  have hd : (X c ^ N' * G c - X c ^ (N + N') * G₀).IsHomogeneous (m + N + N') := by
    refine IsHomogeneous.sub ?_ ?_
    · convert (isHomogeneous_X_pow c N').mul (hG c) using 1
      ring
    · convert (isHomogeneous_X_pow c (N + N')).mul hG₀ using 1
      ring
  have h₂ := Submodule.neg_mem _ (powMemChart_6 I (aevalIteratedPreimage hg I hd h₁) c)
  convert h₂ using 1
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, polynomialEval_19]
  have := hy c
  field_simp
  ring

end Arithmetic.AbelianHeights
