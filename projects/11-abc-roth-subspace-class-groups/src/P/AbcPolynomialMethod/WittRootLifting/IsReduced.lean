import P.AbcPolynomialMethod.GrowthSteps.IsAdmissible
import P.AbcPolynomialMethod.WittRootLifting.WittVectorCharP
import P.AbcPolynomialMethod.WittRootLifting.SubmoduleMemMap

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps.WittVectorCondition
open Arithmetic Arithmetic.V ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.EffectiveForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section General
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem derivationIdentity_2 (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (mvPolynomialInProof_13 c x) = mvPolynomialInProof_13 (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [mvPolynomialInProof_13]
  · intro i; cases i <;> simp [mvPolynomialInProof_13]

theorem wittVectorEqDerivation (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (mvPolynomialInProof_13 c x f) = mvPolynomialInProof_13 (φ ∘ c) (φ ∘ x) f := by
  rw [← derivationIdentity_2]; rfl

theorem elimIdentity (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (evalMvPolynomial c x Θ a) = evalMvPolynomial (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [evalMvPolynomial, Polynomial.hom_eval₂, derivationIdentity_2]

theorem mvPolynomialAeval_2 {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : AevalCondition_3 I c) : AevalCondition_3 I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

theorem isPoint {Φ B : Type} {s : ℕ} (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B) (φ : S →+* S') {c : γ →
    S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : WittVectorMonotoneTheory.IsUnitMvPolynomialCondition_2 𝓜 c T Θ v) :
    WittVectorMonotoneTheory.IsUnitMvPolynomialCondition_2 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← wittVectorEqDerivation]; exact h1.map φ, by rw [← elimIdentity, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← wittVectorEqDerivation, ← elimIdentity, ← map_mul, h3 f]

theorem evalMemTotalDegree {R σ : Type} [CommRing R] (V : ℕ → Set R)
    (hmono : ∀ a b, a ≤ b → V a ⊆ V b) (hint : ∀ m : ℤ, (m : R) ∈ V 0)
    (haddImpl : ∀ c x y, x ∈ V c → y ∈ V c → x + y ∈ V c)
    (hmul : ∀ c c' x y, x ∈ V c → y ∈ V c' → x * y ∈ V (c + c'))
    (z : σ → R) (hz : ∀ i, z i ∈ V 1) (f : MvPolynomial σ ℤ) :
    eval₂ (Int.castRingHom R) z f ∈ V f.totalDegree := by
  classical
  have honeImpl : (1 : R) ∈ V 0 := by simpa using hint 1
  have hpowImpl : ∀ (x : R) (e : ℕ), x ∈ V 1 → x ^ e ∈ V e := by
    intro x e hx
    induction e with
    | zero => simpa using honeImpl
    | succ e ih => rw [pow_succ]; exact hmul _ _ _ _ ih hx
  have hprodImpl : ∀ (d : σ →₀ ℕ) (t : Finset σ), ∏ i ∈ t, z i ^ d i ∈ V (∑ i ∈ t, d i) := by
    intro d t
    induction t using Finset.induction_on with
    | empty => simpa using honeImpl
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact hmul _ _ _ _ (hpowImpl _ _ (hz i)) ih
  rw [eval₂_eq]
  have hsum : ∀ t : Finset (σ →₀ ℕ), t ⊆ f.support →
      ∑ d ∈ t, (Int.castRingHom R) (f.coeff d) * ∏ i ∈ d.support, z i ^ d i ∈ V f.totalDegree := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simpa using hmono 0 _ (Nat.zero_le _) (by simpa using hint 0)
    | insert d t hd ih =>
      intro ht
      rw [Finset.sum_insert hd]
      refine haddImpl _ _ _ ?_ (ih ((Finset.subset_insert _ _).trans ht))
      have h1 := hmul _ _ _ _ (hint (f.coeff d)) (hprodImpl d d.support)
      refine hmono _ _ ?_ (by simpa using h1)
      exact le_totalDegree (ht (Finset.mem_insert_self d t))
  exact hsum _ subset_rfl

end General

section IndexMatrixCondition
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

omit [CharP K p] in
theorem gcongrInProof {y : η → WittVector p S} {c c' : ℕ} {w : WittVector p S}
    (h : elimIdentity_128.CoeffSubmoduleCondition_2 p K n y c w) (hc : c ≤ c') : elimIdentity_128.CoeffSubmoduleCondition_2 p K n y c' w :=
        by
  intro j hj
  refine elimIdentity_128.monotoneInProof_3 p K n y ?_ (h j hj)
  have : (c : ℝ) ≤ c' := by exact_mod_cast hc
  gcongr

theorem derivationInProof_19 (y : η → WittVector p S) {γ ι : Type} (c : γ → WittVector p S)
    (x : ι → WittVector p S) (hc : ∀ i, elimIdentity_128.CoeffSubmoduleCondition_2 p K n y 1 (c i))
    (hx : ∀ i, elimIdentity_128.CoeffSubmoduleCondition_2 p K n y 1 (x i)) (f : MvPolynomial (γ ⊕ ι) ℤ) {d : ℕ}
    (hf : f.totalDegree ≤ d) : elimIdentity_128.CoeffSubmoduleCondition_2 p K n y d (mvPolynomialInProof_13 c x f) := by
  obtain ⟨-, -, -, -, hint, hWittVector_18, hHmono_16, -⟩ := elimIdentity_128.monotoneOneMul p K n η S y
  have h := evalMemTotalDegree (fun e : ℕ => {w | elimIdentity_128.CoeffSubmoduleCondition_2 p K n y e w})
    (fun a b hab w hw => gcongrInProof hw hab) (fun m => by simpa using hint m)
    (fun e a b ha hb => (hWittVector_18 e a b ha hb).1) (fun e e' a b ha hb => hHmono_16 e e' a b ha hb)
    (Sum.elim c x) (fun i => by cases i <;> simp [hc, hx]) f
  exact gcongrInProof h hf

theorem sumMembership_25 (y : η → WittVector p S) {ι : Type} (t : Finset ι)
    (f : ι → WittVector p S) {c : ℕ}
    (h : ∀ i ∈ t, elimIdentity_128.CoeffSubmoduleCondition_2 p K n y c (f i)) : elimIdentity_128.CoeffSubmoduleCondition_2 p K n y c (∑ i ∈
        t, f i) := by
  classical
  obtain ⟨-, -, -, -, hint, hWittVector_18, -⟩ := elimIdentity_128.monotoneOneMul p K n η S y
  induction t using Finset.induction_on with
  | empty => simpa using gcongrInProof (c' := c) (by simpa using hint 0) (Nat.zero_le c)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (hWittVector_18 c _ _ (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).1

theorem castOnePowZero (y : η → WittVector p S) {γ ι : Type} (c : γ → WittVector p S)
    (x : ι → WittVector p S) (hc : ∀ i, elimIdentity_128.CoeffSubmoduleCondition_2 p K n y 1 (c i))
    (hx : ∀ i, elimIdentity_128.CoeffSubmoduleCondition_2 p K n y 1 (x i)) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) {g
        : ℕ}
    (ha : NatDegreeBoundedDegreeCondition g a) {Θ : WittVector p S} {e : ℕ} (hΘ : elimIdentity_128.CoeffSubmoduleCondition_2 p K n y e Θ) :
    elimIdentity_128.CoeffSubmoduleCondition_2 p K n y ((g + g * e : ℕ) : ℝ) (evalMvPolynomial c x Θ a) := by
  obtain ⟨-, -, -, -, hint, -, hHmono_16, -⟩ := elimIdentity_128.monotoneOneMul p K n η S y
  have hpowImpl : ∀ k : ℕ, elimIdentity_128.CoeffSubmoduleCondition_2 p K n y ((e * k : ℕ) : ℝ) (Θ ^ k) := by
    intro k
    induction k with
    | zero =>
      have h := hint 1
      rw [Int.cast_one] at h
      rw [pow_zero, Nat.mul_zero, Nat.cast_zero]
      exact h
    | succ k ih =>
      have h := hHmono_16 _ _ _ _ ih hΘ
      rw [← Nat.mul_succ, ← pow_succ] at h
      exact h
  have h2 : evalMvPolynomial c x Θ a = ∑ k ∈ Finset.range (a.natDegree + 1),
      mvPolynomialInProof_13 c x (a.coeff k) * Θ ^ k :=
    Polynomial.eval₂_eq_sum_range _ _
  rw [h2]
  refine sumMembership_25 y _ _ fun k hk => ?_
  have hk' : k ≤ g := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans ha.1
  have h3 := hHmono_16 _ _ _ _ (derivationInProof_19 y c x hc hx _ (ha.2 k).1) (hpowImpl k)
  refine gcongrInProof h3 ?_
  exact Nat.add_le_add_left (by rw [Nat.mul_comm g e]; exact Nat.mul_le_mul_left e hk') g

omit [CharP K p] in
theorem wittVectorTeichmuller_2 {y : η → WittVector p S} {c : ℕ} {w : WittVector p S}
    (h : elimIdentity_128.CoeffSubmoduleCondition_2 p K n y c w) : elimIdentity_128.CoeffSubmoduleCondition_2 p K n y c
        (WittVector.teichmuller p (w.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hpos]; exact Submodule.zero_mem _

omit [CharP K p] in
theorem wittVectorAlgebraMap (y : η → WittVector p S) (w : WittVector p K) (c : ℕ) :
    elimIdentity_128.CoeffSubmoduleCondition_2 p K n y c (WittVector.map (algebraMap K S) w) := by
  intro j hj
  rw [WittVector.map_coeff]
  refine elimIdentity_128.monotoneInProof_3 p K n y ?_ (elimIdentity_128.algebraMapMemSubmodule_2 p n y _)
  positivity

end IndexMatrixCondition

section Reduction
variable {p : ℕ} {K : Type} [Field K] {n s : ℕ} {S : Type} [CommRing S] [Algebra K S]

def isReducedInProof (K : Type) [Field K] (n : ℕ) {S : Type} [CommRing S] [Algebra K S] (T : Pt p (Fin s) S)
    (θ : S) (N : ℕ) (r : ℝ) : Set S :=
  {z | ∃ A : Fin N → idealMvPowerSeries K (fun _ : Fin s => n), (∀ j, A j ∈ submoduleDep p _ K 1 r) ∧
    z = ∑ j, ev K _ T (A j) * θ ^ (j : ℕ)}

variable {T : Pt p (Fin s) S} {θ : S} {N : ℕ}

theorem depMembership_5 [Fact p.Prime] {ι : Type} {dep : ι → ℕ} (k : K) {r : ℝ} (hr : 0 ≤ r) :
    (C k : idealMvPowerSeries K dep) ∈ submoduleDep p dep K 1 r := by
  classical
  refine depIffSupport.2 fun d hd => ?_
  rw [mem_support_iff, coeff_C] at hd
  split_ifs at hd with h
  · subst h
    simpa [asIdealEqP] using hr
  · exact absurd rfl hd

theorem mulLeMulOfNonnegRightAbsNonneg [Fact p.Prime] {r r' : ℝ} (h : r ≤ r') {z : S} (hz : z ∈ isReducedInProof K n T θ N r) :
    z ∈ isReducedInProof K n T θ N r' := by
  obtain ⟨A, hA, rfl⟩ := hz
  exact ⟨A, fun j => depIffSupport.2 fun d hd => (depIffSupport.1 (hA j) d hd).trans h, rfl⟩

theorem isReducedMembership (r : ℝ) : (0 : S) ∈ isReducedInProof K n T θ N r :=
  ⟨0, fun _ => Submodule.zero_mem _, by simp⟩

theorem addMemIsReduced {r : ℝ} {z z' : S} (hz : z ∈ isReducedInProof K n T θ N r)
    (hz' : z' ∈ isReducedInProof K n T θ N r) :
    z + z' ∈ isReducedInProof K n T θ N r := by
  obtain ⟨A, hA, rfl⟩ := hz
  obtain ⟨A', hA', rfl⟩ := hz'
  refine ⟨A + A', fun j => Submodule.add_mem _ (hA j) (hA' j), ?_⟩
  simp [add_mul, Finset.sum_add_distrib]

theorem isReducedMembership_2 {r : ℝ} (k : K) {z : S} (hz : z ∈ isReducedInProof K n T θ N r) :
    k • z ∈ isReducedInProof K n T θ N r := by
  obtain ⟨A, hA, rfl⟩ := hz
  refine ⟨k • A, fun j => Submodule.smul_mem _ k (hA j), ?_⟩
  simp [Finset.smul_sum]

theorem sumMemIsReduced {r : ℝ} {ι : Type} (t : Finset ι) (f : ι → S)
    (h : ∀ i ∈ t, f i ∈ isReducedInProof K n T θ N r) :
    ∑ i ∈ t, f i ∈ isReducedInProof K n T θ N r := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isReducedMembership r
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact addMemIsReduced (h i (Finset.mem_insert_self i t))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mulMemIsReduced [Fact p.Prime] {r d : ℝ} {Q : idealMvPowerSeries K (fun _ : Fin s => n)}
    (hQ : Q ∈ submoduleDep p _ K 1 d) {z : S}
    (hz : z ∈ isReducedInProof K n T θ N r) :
    ev K _ T Q * z ∈ isReducedInProof K n T θ N (d + r) := by
  obtain ⟨A, hA, rfl⟩ := hz
  refine ⟨fun j => Q * A j, fun j => mulMemDep hQ (hA j), ?_⟩
  simp [Finset.mul_sum, mul_assoc]

theorem powMemIsReduced_2 [Fact p.Prime] {j : ℕ} (hj : j < N) :
    θ ^ j ∈ isReducedInProof K n T θ N 0 := by
  classical
  refine ⟨fun i => if i = ⟨j, hj⟩ then 1 else 0, fun i => ?_, ?_⟩
  · by_cases hi : i = ⟨j, hj⟩
    · simpa [hi] using depMembership_5 (p := p) (dep := fun _ : Fin s => n) (1 : K) le_rfl
    · simp only [hi, ↓reduceIte]; exact Submodule.zero_mem _
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun i _ hi => by simp [hi]) (by simp)]
    simp

theorem powMemIsReduced [Fact p.Prime] {w : ℝ} (hw : 0 ≤ w) (ω : Fin N → idealMvPowerSeries K (fun _ : Fin s => n))
    (hω : ∀ k, ω k ∈ submoduleDep p _ K 1 w) (hθ : θ ^ N = -∑ k : Fin N, ev K _ T (ω k) * θ ^ (k : ℕ))
    (e : ℕ) :
    θ ^ e ∈ isReducedInProof K n T θ N (e * w) := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    by_cases he : e < N
    · exact mulLeMulOfNonnegRightAbsNonneg (by positivity) (powMemIsReduced_2 he)
    obtain ⟨m, rfl⟩ : ∃ m, e = N + m := ⟨e - N, by omega⟩
    rw [pow_add, hθ, neg_mul, Finset.sum_mul]
    have hneg : ∀ z : S, z ∈ isReducedInProof K n T θ N ((N + m : ℕ) * w) →
        -z ∈ isReducedInProof K n T θ N ((N + m : ℕ) * w) := fun z hz => by
      simpa using isReducedMembership_2 (-1 : K) hz
    refine hneg _ (sumMemIsReduced _ _ fun k _ => ?_)
    rw [mul_assoc, ← pow_add]
    have h1 := mulMemIsReduced (hω k) (ih (k + m) (by omega))
    refine mulLeMulOfNonnegRightAbsNonneg ?_ h1
    have hk : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2
    push_cast
    nlinarith

theorem zMemIsReduced [Fact p.Prime] {g : ℕ} (ω : Fin N → idealMvPowerSeries K (fun _ : Fin s => n))
    (hω : ∀ k, ω k ∈ submoduleDep p _ K 1 (g * ((p : ℝ) / p ^ n)))
    (hθ : θ ^ N = -∑ k : Fin N, ev K _ T (ω k) * θ ^ (k : ℕ)) {r : ℝ} {z : S}
    (hz : z ∈ elimIdentity_128.submoduleInProof_17 p K n (fun o : Option (Fin s) =>
        o.elim (WittVector.teichmuller p θ) T) r) :
    z ∈ isReducedInProof K n T θ N ((g + 1) * r) := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hz
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum]
  refine sumMemIsReduced _ _ fun a ha => ?_
  have hdegImpl : asIdealEqP p 1 a ≤ r := (depIffSupport.1 hQ) a ha
  rw [show monomial a (Q.coeff a) = Q.coeff a • monomial a
      (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul]
  refine isReducedMembership_2 _ ?_
  rcases elimIdentity_128.elimIdentity_13 p K n T θ a with h | ⟨m, b, h, hd⟩
  · rw [h]; exact isReducedMembership _
  have hb : 0 ≤ asIdealEqP p 1 b := degreeNonneg (fun _ => zero_le_one) b
  have hmqImpl : 0 ≤ (m : ℝ) * ((p : ℝ) / p ^ n) := mul_nonneg (Nat.cast_nonneg m) hq
  have hmonImpl : monomial b (1 : K) ∈ submoduleDep p (fun _ : Fin s => n) K 1 (asIdealEqP p 1 b) :=
      depIffSupport.2 fun a' ha' => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  rw [h, mul_comm (θ ^ m)]
  have h1 := mulMemIsReduced hmonImpl (powMemIsReduced (mul_nonneg (Nat.cast_nonneg g) hq) ω hω hθ m)
  refine mulLeMulOfNonnegRightAbsNonneg ?_ h1
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have e1 : (m : ℝ) * (g * ((p : ℝ) / p ^ n)) = g * (m * ((p : ℝ) / p ^ n)) := by ring
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left (show (m : ℝ) * ((p : ℝ) / p ^ n) ≤ r by linarith) hg]

end Reduction

end ExplicitBounds.NumberFieldAbc.GrowthSteps.WittVectorCondition
