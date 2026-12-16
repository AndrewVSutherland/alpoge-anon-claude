import P.AbcPolynomialMethod.WittCoordinatePolynomials.AevalConditionIsUnitCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval

section

noncomputable section
namespace Arithmetic.V.UniformlyEncardCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Polynomial

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

def submoduleInProof_17 {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (k : ℝ) :
    Submodule K S :=
  (submoduleDep p (fun _ : η => n) K 1 k).map (ev K _ x).toLinearMap

def OfEquivEquivCondition {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (c : ℝ)
    (a : WittVector p S) : Prop :=
  ∀ j < n, a.coeff j ∈ submoduleInProof_17 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n)
end

def PrimeCharPCondition_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S),
    Monotone (submoduleInProof_17 p K n x) ∧ (1 : S) ∈ submoduleInProof_17 p K n x 0 ∧
    (∀ a b y z, y ∈ submoduleInProof_17 p K n x a → z ∈ submoduleInProof_17 p K n x b → y * z ∈ submoduleInProof_17 p K n x (a + b)) ∧
    (∀ l, OfEquivEquivCondition p K n x 1 (x l)) ∧ (∀ m : ℤ, OfEquivEquivCondition p K n x 0 m) ∧
    (∀ (c : ℕ) a b, OfEquivEquivCondition p K n x c a → OfEquivEquivCondition p K n x c b → OfEquivEquivCondition p K n x c (a + b) ∧
        OfEquivEquivCondition p K n x c (-a)) ∧
    (∀ (c c' : ℕ) a b, OfEquivEquivCondition p K n x c a → OfEquivEquivCondition p K n x c' b →
        OfEquivEquivCondition p K n x (c + c' : ℕ) (a * b)) ∧
    ∀ (η' : Type) (y : η' → WittVector p S) (c : ℕ) (k : ℝ), (∀ l, OfEquivEquivCondition p K n x c (y l)) →
      submoduleInProof_17 p K n y k ≤ submoduleInProof_17 p K n x (c * k)

def PrimeCharPCondition_41 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S) (v u : S) (c k : ℕ), 0 < n → v * u = 1 →
    OfEquivEquivCondition p K n x c (WittVector.teichmuller p v) →
    ∀ y ∈ submoduleInProof_17 p K n (fun o : Option η => o.elim (WittVector.teichmuller p u) x) k,
      v ^ (k * p ^ (n - 1)) * y ∈ submoduleInProof_17 p K n x ((c + 1) * k : ℕ)

def PrimeCharPCondition_74 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n N : ℕ)
    (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S) (e : Fin N → S) (k : ℝ), 0 < n →
    (∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) →
    ∀ y ∈ submoduleInProof_17 p K n (fun o : Option η => o.elim (WittVector.teichmuller p e)
      fun l => WittVector.map (Pi.constRingHom (Fin N) S) (x l)) k, ∑ i, y i ∈ submoduleInProof_17 p K n x k

def expBound {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S) (i : Fin N) : S :=
  (derivative (∏ j, (X - C (ε j)))).eval (ε i) * ε i

def IsDomainEvalCondition : Prop := ∀ (S : Type) [CommRing S] [IsDomain S] (N : ℕ) (Θ : Fin N → S) (ϑ u : S),
  let W := ∏ i, (X - C (Θ i))
  let η := W.eval ϑ * u
  let ε := fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u
  u * (derivative W).eval ϑ = 1 → η ≠ 0 → (∀ i, ε i * (ϑ - Θ i) = η) ∧
    (∀ j < N, (∏ i, (X - C (ε i))).coeff j =
        (-1) ^ (N - j) * (hasseDeriv (N - j) W).eval ϑ * η ^ (N - j - 1) * u) ∧
    ∀ (M : ℕ) (a : S[X]) (i : Fin N), a.natDegree ≤ M →
      ε i ^ M * a.eval (Θ i) = ∑ j : Fin (M + 1),
          (hasseDeriv j a).eval ϑ * (-η) ^ (j : ℕ) * ε i ^ (M - j)

def PrimeCharPCondition_36 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharP Ω p] [IsAlgClosed Ω]
  (W : (WittVector p Ω)[X]), W.Monic → (W.map WittVector.constantCoeff).Separable →
    ∃ Θ : Fin W.natDegree → WittVector p Ω, W = ∏ i, (X - C (Θ i)) ∧ Function.Injective fun i =>
        (Θ i).coeff 0

def PrimeWittVectorCondition : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ) (p : ℕ)
    [Fact p.Prime] (n : ℕ)
  (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p)) (f : φ) (Q₀ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : σ => n) (k : ℝ),
      0 < n → 𝒜.W = X →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (ResidueGeometry.PrimeFieldClosure p) Ω] (x : Pt p (σ ⊕ ν) Ω)
        (β : WittVector p Ω)
      (Z : Pt p ζ Ω), let c' := fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) Ω) (c g)
      Function.Injective (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) x) →
          (derivationInProof_2 c' x 𝒜.D).coeff 0 ≠ 0 →
      (∀ i, derivationInProof_2 c' x 𝒜.D * Z i = evalDerivation c' x 0 (𝒜.z f i)) → derivationInProof_2 c' x 𝒜.D * β =
          evalDerivation c' x 0 (𝒜.β f) →
      ∃ y ∈ submoduleInProof_17 p (ResidueGeometry.PrimeFieldClosure p) n Z k,
        ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * y) →
    ∃ R ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 k, 𝒜.SubfieldWittVectorCondition p n c f Q₀ R

abbrev Base (N M : ℕ) (ζ : Type) : Type := Fin N ⊕ Option ζ × Fin (M + 1) ⊕ Unit

structure ElimInrCondition {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)
    (ℬ : UniformlyEncardCondition γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ) : Prop where
  trivial : ℬ.W = X
  values : ∀ (S : Type) [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S), IsUnit (derivationInProof_2 c x ℬ.D) →
    let χ := derivationInProof_2 c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    ∃ u : S, u * (derivative (𝒜.W.map χ)).eval ϑ = 1 ∧ IsUnit (χ 𝒜.D) ∧ ∀ f,
        IsUnit (((𝒜.β f).map χ).eval ϑ) ∧
      let η := (𝒜.W.map χ).eval ϑ * u
      (∀ β, derivationInProof_2 c x ℬ.D * β = evalDerivation c x 0 (ℬ.β f) → χ 𝒜.D * β = ((𝒜.β f).map χ).eval ϑ) ∧
      ∀ Z : Base 𝒜.W.natDegree M ζ → S, (∀ w, derivationInProof_2 c x ℬ.D * Z w = evalDerivation c x 0 (ℬ.z f w)) →
        (∀ j, Z (.inl j) = (-1) ^ (𝒜.W.natDegree - j) *
            (hasseDeriv (𝒜.W.natDegree - j) (𝒜.W.map χ)).eval ϑ *
          η ^ (𝒜.W.natDegree - j - 1) * u) ∧
        (∀ i j, χ 𝒜.D * Z (.inr (.inl (some i, j))) =
            (hasseDeriv j ((𝒜.z f i).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        (∀ j, ((𝒜.β f).map χ).eval ϑ * Z (.inr (.inl (none, j))) =
          (hasseDeriv j ((𝒜.β f).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        MvPolynomial.aeval (fun j => Z (.inl j)) τ * Z (.inr (.inr ())) = 1
  ne_zero : ∀ (F : Type) [Field F] (c : γ → F) (x : σ ⊕ Option ν → F),
    let χ := derivationInProof_2 c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    χ 𝒜.D ≠ 0 → (𝒜.W.map χ).eval ϑ = 0 → (derivative (𝒜.W.map χ)).eval ϑ ≠ 0 →
      (∀ f, ((𝒜.β f).map χ).eval ϑ ≠ 0) →
      MvPolynomial.aeval (fun j : Fin 𝒜.W.natDegree => if (j : ℕ) + 1 =
          𝒜.W.natDegree then (-1 : F) else 0) τ ≠ 0 →
      derivationInProof_2 c x ℬ.D ≠ 0

def MvPolynomialAevalCondition_6 {N : ℕ} (E : ℕ) (τ : MvPolynomial (Fin N) ℤ) : Prop :=
  ∀ (S : Type) [CommRing S] (ε : Fin N → S),
  MvPolynomial.aeval (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) τ = ∑ i, expBound ε i ^ E

end Arithmetic.V.UniformlyEncardCondition

end

end

section

noncomputable section
namespace Arithmetic.V.UniformlyEncardCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem finsuppEqMul_5 {ι : Type} {dep : ι → ℕ} (p : ℕ) (w : elimInr dep) (e : ℕ) :
    asIdealEqP p (1 : ι → ℝ) (Finsupp.single w e) = e * natDegreeBound p w := by
  simp [asIdealEqP, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem depEqCoeff_4 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι S : Type} [CommRing S]
    [Algebra K S]
    {dep : ι → ℕ} (z : ι → WittVector p S) (w : elimInr dep) (e : ℕ) (a : ProjectiveVarietiesCondition dep) :
    ev K dep z (monomial (Finsupp.single w e + a) 1) =
        (z w.1.1).coeff w.1.2 ^ e * ev K dep z (monomial a 1) := by
  rw [show monomial (Finsupp.single w e + a) (1 : K) =
      monomial (Finsupp.single w e) 1 * monomial a 1 by
    rw [monomial_mul_monomial, one_mul], map_mul, ← X_pow_eq_monomial, map_pow]
  simp only [ev, aeval_X]

theorem elimIdentity_13 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {η S : Type}
    [CommRing S]
    [Algebra K S] (x : η → WittVector p S) (u : S) (a : ProjectiveVarietiesCondition fun _ : Option η => n) :
    ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) = 0 ∨
      ∃ (m : ℕ) (b : ProjectiveVarietiesCondition fun _ : η => n),
        ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) =
          u ^ m * ev K _ x (monomial b 1) ∧
        asIdealEqP p 1 a = m * ((p : ℝ) / p ^ n) + asIdealEqP p 1 b := by
  induction a using Finsupp.induction
  · exact Or.inr ⟨0, 0, by simp, by simp [asIdealEqP]⟩
  next w e a _ he ih =>
    rw [depEqCoeff_4, mLeAdd, finsuppEqMul_5]
    rcases ih with h | ⟨m, b, h, hd⟩
    · exact Or.inl (by rw [h, mul_zero])
    obtain ⟨⟨o, j⟩, hj⟩ := w
    have hj' : j < n := hj
    cases o with
    | none =>
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · refine Or.inr ⟨e + m, b, ?_, ?_⟩
        · show (WittVector.teichmuller p u).coeff 0 ^ e *
              ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) =
            u ^ (e + m) * ev K _ x (monomial b 1)
          rw [h, WittVector.teichmuller_coeff_zero]
          ring
        · show (e : ℝ) * natDegreeBound (dep := fun _ : Option η => n) p ⟨(none, 0), hj'⟩ + asIdealEqP p 1 a =
            ((e + m : ℕ) : ℝ) * ((p : ℝ) / p ^ n) + asIdealEqP p 1 b
          rw [hd]
          simp only [natDegreeBound, zero_add, pow_one]
          push_cast
          ring
      · left
        show (WittVector.teichmuller p u).coeff j ^ e *
            ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) = 0
        rw [WittVector.teichmuller_coeff_pos (p := p) u j hpos, zero_pow he, zero_mul]
    | some l =>
      refine Or.inr ⟨m, Finsupp.single (@id (elimInr fun _ : η => n) ⟨(l, j), hj'⟩) e + b, ?_, ?_⟩
      · calc _ = (x l).coeff j ^ e * (u ^ m * ev K _ x (monomial b 1)) :=
              congrArg (fun t => (x l).coeff j ^ e * t) h
          _ = u ^ m * ((x l).coeff j ^ e * ev K _ x (monomial b 1)) := by ring
          _ = _ := congrArg (fun t => u ^ m * t)
              (depEqCoeff_4 p K x ⟨(l, j), hj'⟩ e b).symm
      · rw [mLeAdd, finsuppEqMul_5, hd]
        simp only [natDegreeBound, id]
        ring

theorem submoduleMemMap : PrimeCharPCondition_41 := by
  intro p _ K _ _ n η S _ _ x v u c k hn hvu hvImpl y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨P, hP, hPv⟩ := Submodule.mem_map.1 (hvImpl 0 hn)
  rw [AlgHom.toLinearMap_apply, WittVector.teichmuller_coeff_zero] at hPv
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) < (p : ℝ) / p ^ n := div_pos hp (pow_pos hp n)
  have hLogBound_45 : ((k * p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / p ^ n) = k := by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    rw [pow_succ]
    field_simp
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hdegImpl : asIdealEqP p 1 a ≤ k := (depIffSupport.1 hQ) a ha
  rw [show monomial a (Q.coeff a) = Q.coeff a • monomial a
      (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  rcases elimIdentity_13 p K n x u a with h | ⟨m, b, h, hd⟩
  · rw [h, mul_zero]
    exact Submodule.zero_mem _
  have hb : 0 ≤ asIdealEqP p 1 b := degreeNonneg (fun _ => zero_le_one) b
  have hmqImpl : 0 ≤ (m : ℝ) * ((p : ℝ) / p ^ n) := mul_nonneg (Nat.cast_nonneg m) hq.le
  have hm : m ≤ k * p ^ (n - 1) := by
    have : (m : ℝ) * ((p : ℝ) / p ^ n) ≤ ((k * p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / p ^ n) := by
      rw [hLogBound_45]
      linarith
    exact_mod_cast le_of_mul_le_mul_right this hq
  rw [h, show v ^ (k * p ^ (n - 1)) * (u ^ m * ev K _ x (monomial b 1)) =
      v ^ (k * p ^ (n - 1) - m) * ev K _ x (monomial b 1) by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_add]
    rw [mul_assoc, ← mul_assoc (v ^ m), ← mul_pow, hvu, one_pow, one_mul]]
  have hmonImpl : monomial b (1 : K) ∈ submoduleDep p (fun _ : η => n) K 1 (asIdealEqP p 1 b) :=
      depIffSupport.2 fun a' ha' => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  refine Submodule.mem_map.2 ⟨P ^ (k * p ^ (n - 1) - m) * monomial b 1,
      depIffSupport.2 fun a' ha' => ?_, by
    rw [AlgHom.toLinearMap_apply, map_mul, map_pow, hPv]⟩
  refine (depIffSupport.1 (mulMemDep (powMemDep hP (k * p ^ (n - 1) - m)) hmonImpl) a' ha').trans ?_
  have e1 : (c : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ n = c * ((p : ℝ) / p ^ n) := by
    rw [zero_add, pow_one, mul_div_assoc]
  have e2 : (((k * p ^ (n - 1) : ℕ) : ℝ) - m) * (c * ((p : ℝ) / p ^ n)) =
      c * k - c * (m * ((p : ℝ) / p ^ n)) := by
    rw [← hLogBound_45]
    ring
  have e3Impl : (((c + 1) * k : ℕ) : ℝ) = c * k + k := by
    push_cast
    ring
  rw [e1, Nat.cast_sub hm, e2, e3Impl]
  nlinarith [mul_nonneg (Nat.cast_nonneg c : (0 : ℝ) ≤ c) hmqImpl]

end Arithmetic.V.UniformlyEncardCondition

end

end

section

noncomputable section
namespace Arithmetic.V.UniformlyEncardCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Polynomial

namespace HeightOneSpectrumValuationIdentity

theorem rootMembership {K R σ : Type} [Field K] [CommRing R] [Algebra K R]
    (F : ℝ → Submodule K R)
    (hF : Monotone F) (h1 : (1 : R) ∈ F 0)
    (hmul : ∀ a b (y z : R), y ∈ F a → z ∈ F b → y * z ∈ F (a + b))
    (w : σ → ℝ) (f : σ → R) (hf : ∀ v, f v ∈ F (w v)) (Q : MvPolynomial σ K) (γ : ℝ)
    (hQ : ∀ m ∈ Q.support, Finsupp.weight w m ≤ γ) : MvPolynomial.aeval f Q ∈ F γ := by
  have hpowImpl : ∀ v (k : ℕ), f v ^ k ∈ F (k * w v) := by
    intro v k
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      have e : ((k + 1 : ℕ) : ℝ) * w v = k * w v + w v := by push_cast; ring
      rw [pow_succ, e]
      exact hmul _ _ _ _ ih (hf v)
  have hmonImpl : ∀ m : σ →₀ ℕ, m.prod (fun v k => f v ^ k) ∈ F (Finsupp.weight w m) := by
    intro m
    refine Finsupp.induction m ?_ ?_
    · simpa using h1
    · intro v k m _ _ ih
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index (h := fun x k => f x ^ k) (pow_zero _), map_add,
            Finsupp.weight_single,
        nsmul_eq_mul]
      exact hmul _ _ _ _ (hpowImpl v k) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hF (hQ m hm) (hmonImpl m))

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
  (x : η → WittVector p S)

theorem monotoneInProof_3 : Monotone (submoduleInProof_17 p K n x) := by
  intro a b hab y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨Q, depIffSupport.2 fun m hm => (depIffSupport.1 hQ m hm).trans hab, rfl⟩

theorem mulMemAdd {a b : ℝ} {y z : S} (hy : y ∈ submoduleInProof_17 p K n x a)
    (hz : z ∈ submoduleInProof_17 p K n x b) :
    y * z ∈ submoduleInProof_17 p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.1 hz
  exact Submodule.mem_map.2 ⟨Q * R, mulMemDep hQ hR, by simp⟩

theorem submoduleZeroMemMem : (1 : S) ∈ submoduleInProof_17 p K n x 0 := by
  classical
  refine Submodule.mem_map.2 ⟨1, depIffSupport.2 fun m hm => ?_, by simp⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
  split_ifs at hm with h
  · subst h; simp [asIdealEqP]
  · exact absurd rfl hm

theorem mulMembership_16 (m : ℤ) {γ : ℝ} {y : S} (hy : y ∈ submoduleInProof_17 p K n x γ) :
    (m : S) * y ∈ submoduleInProof_17 p K n x γ := by
  rw [← zsmul_eq_mul]
  exact zsmul_mem hy m

theorem monomialMemPow (v : elimInr fun _ : η => n) :
    (x v.1.1).coeff v.1.2 ∈ submoduleInProof_17 p K n x (natDegreeBound p v) := by
  classical
  refine Submodule.mem_map.2 ⟨MvPolynomial.X v, depIffSupport.2 fun m hm => ?_, by simp [ev]⟩
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  simp [asIdealEqP, Finsupp.weight_single]

theorem mvPolynomialMemPow {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {b : ℕ} (hb : 0 < b) :
    MvPolynomial.aeval e (MvPolynomial.esymm (Fin N) K b) ∈ submoduleInProof_17 p K n x ((p : ℝ) / p ^ n) := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  set s := Multiset.map e Finset.univ.val with hs
  have hcard : Multiset.card s = N := by simp [hs]
  rcases lt_or_ge N b with isIntegralAdjoin_72 | isIntegralAdjoin_72
  · rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by rw [hcard]; exact isIntegralAdjoin_72)]
    simp
  · have hprodImpl : (s.map fun t => X - C t).prod = ∏ i, (X - C (e i)) := by
      rw [hs, Multiset.map_map]; rfl
    have hc := Multiset.prod_X_sub_C_coeff s (k := N - b) (by omega)
    rw [hprodImpl, hcard, Nat.sub_sub_self isIntegralAdjoin_72] at hc
    obtain ⟨l, hl⟩ := he (N - b) (by omega)
    have hsbImpl : s.esymm b = (-1) ^ b * (x l).coeff 0 := by
      rw [← hl, hc, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨b, rfl⟩, one_mul]
    rw [hsbImpl]
    have hvImpl : (x l).coeff 0 ∈ submoduleInProof_17 p K n x ((p : ℝ) / p ^ n) := by
      simpa [natDegreeBound] using monomialMemPow (K := K) x (⟨(l, 0), hn⟩ : elimInr fun _ : η => n)
    rcases neg_one_pow_eq_or S b with h | h <;> rw [h]
    · simpa using hvImpl
    · simpa using neg_mem hvImpl

theorem sumMemPow {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) (a : ℕ) :
    ∑ i, e i ^ a ∈ submoduleInProof_17 p K n x (a * ((p : ℝ) / p ^ n)) := by
  have hu : 0 ≤ (p : ℝ) / p ^ n := by positivity
  have key : ∀ a : ℕ, MvPolynomial.aeval e (MvPolynomial.psum (Fin N) K a) ∈
      submoduleInProof_17 p K n x (a * ((p : ℝ) / p ^ n)) := by
    intro a
    refine Nat.strong_induction_on a fun a ih => ?_
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have h := mulMembership_16 x (N : ℤ) (submoduleZeroMemMem (K := K) (n := n) x)
      simpa [MvPolynomial.psum] using h
    · rw [MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) K a ha]
      simp only [map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast]
      refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun c hc => ?_)
      · have h := mulMembership_16 x ((-1) ^ (a + 1) * a)
            (mvPolynomialMemPow (K := K) x e hn he ha)
        push_cast at h
        refine monotoneInProof_3 (K := K) (n := n) x ?_ h
        have : (1 : ℝ) ≤ a := by exact_mod_cast ha
        nlinarith
      · obtain ⟨hc1, hc2Impl⟩ := Finset.mem_filter.1 hc
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hc1
        have hC2NeNonZeroDivisors : 0 < c.1 ∧ c.1 < a := by simpa using hc2Impl
        have h := mulMembership_16 x ((-1) ^ c.1)
          (mulMemAdd x (mvPolynomialMemPow (K := K) x e hn he hC2NeNonZeroDivisors.1) (ih c.2 (by omega)))
        push_cast at h
        rw [← mul_assoc] at h
        refine monotoneInProof_3 (K := K) (n := n) x ?_ h
        have h1 : (1 : ℝ) + c.2 ≤ a := by exact_mod_cast (by omega : 1 + c.2 ≤ a)
        nlinarith [mul_nonneg (sub_nonneg.2 h1) hu]
  simpa [MvPolynomial.psum] using key a

variable (K n) in
def submoduleInProof_348 {N : ℕ} (e : Fin N → S) (γ : ℝ) : Submodule K (Fin N → S) :=
  Submodule.span K {f | ∃ (a : ℕ) (s : S), s ∈ submoduleInProof_17 p K n x (γ - a * ((p : ℝ) / p ^ n)) ∧
    f = fun i => e i ^ a * s}

theorem monotoneSubmodule_3 {N : ℕ} (e : Fin N → S) : Monotone (submoduleInProof_348 K n x e) := by
  intro a b hab
  refine Submodule.span_mono ?_
  rintro f ⟨c, s, hs, rfl⟩
  exact ⟨c, s, monotoneInProof_3 x (by linarith) hs, rfl⟩

theorem submoduleMembership_57 {N : ℕ} (e : Fin N → S) : (1 : Fin N → S) ∈ submoduleInProof_348 K n x e 0 :=
  Submodule.subset_span ⟨0, 1, by simpa using submoduleZeroMemMem (K := K) (n := n) x, by
      funext i; simp⟩

theorem mulMemSubmodule_8 {N : ℕ} (e : Fin N → S) {a b : ℝ} {f g : Fin N → S}
    (hf : f ∈ submoduleInProof_348 K n x e a) (hg : g ∈ submoduleInProof_348 K n x e b) :
        f * g ∈ submoduleInProof_348 K n x e (a + b) := by
  have h := Submodule.mul_mem_mul hf hg
  unfold submoduleInProof_348 at h
  rw [Submodule.span_mul_span] at h
  refine (Submodule.span_le.2 ?_) h
  rintro _ ⟨_, ⟨c, s, hs, rfl⟩, _, ⟨d, t, ht, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨c + d, s * t,
      monotoneInProof_3 x (le_of_eq ?_) (mulMemAdd x hs ht), ?_⟩
  · push_cast; ring
  · funext i; simp only [Pi.mul_apply]; ring

theorem sumMembership_33 {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {γ : ℝ} {f : Fin N → S}
    (hf : f ∈ submoduleInProof_348 K n x e γ) : ∑ i, f i ∈ submoduleInProof_17 p K n x γ := by
  let L : (Fin N → S) →ₗ[K] S :=
    { toFun := fun f => ∑ i, f i
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.smul_sum] }
  suffices h : submoduleInProof_348 K n x e γ ≤ (submoduleInProof_17 p K n x γ).comap L from h hf
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, s, hs, rfl⟩
  have h := mulMemAdd x hs (sumMemPow (K := K) x e hn he a)
  rw [sub_add_cancel] at h
  change ∑ i, e i ^ a * s ∈ submoduleInProof_17 p K n x γ
  rw [← Finset.sum_mul, mul_comm]
  exact h

end

end HeightOneSpectrumValuationIdentity

open HeightOneSpectrumValuationIdentity in
theorem submoduleMemMap_2 : PrimeCharPCondition_74 := by
  intro p _ K _ _ n N η S _ _ x e k hn he y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  refine sumMembership_33 x e hn he ?_
  simp only [AlgHom.toLinearMap_apply, ev]
  refine rootMembership (submoduleInProof_348 K n x e) (monotoneSubmodule_3 x e) (submoduleMembership_57 x e)
    (fun a b f g => mulMemSubmodule_8 x e) (fun v => (1 : Option η → ℝ) v.1.1 * natDegreeBound p v) _ ?_ Q k
    fun m hm => depIffSupport.1 hQ m hm
  rintro ⟨⟨_ | l, j⟩, hj⟩
  · cases j with
    | zero => exact Submodule.subset_span ⟨1, 1, monotoneInProof_3 x (le_of_eq (by simp [natDegreeBound]))
        (submoduleZeroMemMem (K := K) (n := n) x), by funext i; simp⟩
    | succ j => simp [WittVector.teichmuller_coeff_pos]
  · exact Submodule.subset_span ⟨0, _, by
        simpa [natDegreeBound] using monomialMemPow (K := K) x ⟨(l, j), hj⟩,
      by funext i; simp⟩

end Arithmetic.V.UniformlyEncardCondition

end

end
