import P.NumberFieldAbc.CharPElimination.Coeff
import P.NumberFieldAbc.HasseDerivatives.NatDegreeMvPolynomial

noncomputable section
namespace Arithmetic.FixedDegree
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V Arithmetic.WittVectorMethod.RationalPointInProof
open Arithmetic.V.DegreeOneTransfer (specialize XIdentityGetCondition LeadInlCarrier InrInlCarrier inrInl_2)
open Arithmetic.V.DegreeOneTransfer.DenCofCondition (wittVector_19 wittVectorEqCoeff_2 derivationIdentity_4 coeffIdentity_9 qMemDep)
open Arithmetic.V.EffectiveForm (Bounded)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)
open Fintype (card)
open Arithmetic.AllDegreesForm

private lemma addLePow_23 {g n k c k' : ℕ} (hn : n ≤ g) (hk : k ≤ g) (hc : c ≤ g)
    (hk' : (g + 2) ^ 20 ≤ k') :
    g + n * k + (1 + c * g) ≤ (g + 2) ^ 3 ∧ 2 + n * k ≤ (g + 2) ^ 3 ∧
      2 * (g + 2) ^ 3 + 2 * (g + 2) ^ 8 ≤ (g + 2) ^ 12 ∧ (g + 2) ^ 3 ≤ k' ∧ n * k + 2 ≤ k' := by
  have hnk : n * k ≤ g * g := Nat.mul_le_mul hn hk
  have hcg : c * g ≤ g * g := Nat.mul_le_mul_right _ hc
  have h3 : (g + 2) ^ 3 = g * g * g + 6 * (g * g) + 12 * g + 8 := by ring
  have coreCondition_54 : (g + 2) ^ 3 ≤ (g + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have expInProof_148 : 16 ≤ (g + 2) ^ 4 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (show 2 ≤ g + 2 by omega) 4)
  have memComplSingletonIff : (g + 2) ^ 3 ≤ k' := le_trans (Nat.pow_le_pow_right (by omega) (by norm_num)) hk'
  refine ⟨by omega, by omega, ?_, memComplSingletonIff, by omega⟩
  calc 2 * (g + 2) ^ 3 + 2 * (g + 2) ^ 8 ≤ 16 * (g + 2) ^ 8 := by omega
    _ ≤ (g + 2) ^ 4 * (g + 2) ^ 8 := Nat.mul_le_mul_right _ expInProof_148
    _ = (g + 2) ^ 12 := by ring

private lemma qEqCof {φ S : Type} [Fintype φ] [DecidableEq φ] [CommRing S] {A : ℕ}
    {q d e M U mu cof x0 den zMod_273 subInProof_4 elimTraceEnd_5 : S} {y g n0 n1 b v ρ π : φ → S}
    (hde : d * e = 1) (hvb : ∀ f, v f * b f = 1) (hDenEqOne : den * zMod_273 = 1)
    (hq : ∀ f, q = e * b f * ρ f + π f)
    (hidImpl : den * ∏ f, b f =
      cof * x0 ^ A * M * ∑ f, y f * n1 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f')
    (hM : M * ∑ f, y f * n1 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f' =
      U * (∑ f, g f * n0 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f' +
        mu * ∑ f, y f * n1 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f'))
    (hP : subInProof_4 = M * ∑ f, y f * n1 f ^ A * ρ f)
    (hQ : elimTraceEnd_5 = ∑ f, g f * n0 f ^ A * ρ f + mu * ∑ f, y f * n1 f ^ A * ρ f) :
    q = subInProof_4 * (cof * x0 ^ A * zMod_273) + ∑ f, π f * (cof * x0 ^ A * zMod_273 * M * y f * n1 f ^ A * d * v f) ∧
      subInProof_4 - U * elimTraceEnd_5 =
        -∑ f, π f * (d * v f * (M * y f * n1 f ^ A - U * g f * n0 f ^ A - U * mu * y f * n1
            f ^ A)) := by
  have hρ : ∀ f, ρ f = d * v f * (q - π f) := fun f => by
    linear_combination (-(d * v f)) * hq f - ρ f * (v f * b f) * hde - ρ f * hvb f
  have hV : ∀ a : φ → S, (∑ f, a f * ∏ f' ∈ Finset.univ.erase f, b f') * ∏ f, v f = ∑ f,
      a f * v f := by
    intro a
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    have h1 : (∏ f' ∈ Finset.univ.erase f, b f') * ∏ f' ∈ Finset.univ.erase f, v f' = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun f' _ => by rw [mul_comm]; exact hvb f'
    rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ f)]
    linear_combination (a f * v f) * h1
  have hbasisInProof : (∏ f, b f) * ∏ f, v f = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun f _ => by rw [mul_comm]; exact hvb f
  have h2 := hV fun f => y f * n1 f ^ A * d
  have h3 := hV fun f => g f * n0 f ^ A * d
  simp only [mul_assoc] at h2 h3
  have hs : ∀ a : φ → S, ∑ f, a f * ρ f = q * ∑ f, a f * (d * v f) - ∑ f,
      π f * (a f * (d * v f)) := by
    intro a
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => by rw [hρ f]; ring
  have hsy := hs fun f => y f * n1 f ^ A
  have hsg := hs fun f => g f * n0 f ^ A
  have primrecSuccPolynomial : ∑ f, π f * (cof * x0 ^ A * zMod_273 * M * y f * n1 f ^ A * d * v f) =
      cof * x0 ^ A * zMod_273 * M * ∑ f, π f * (y f * n1 f ^ A * (d * v f)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
  have hAsIdealNotMem : ∑ f, π f * (d * v f * (M * y f * n1 f ^ A - U * g f * n0 f ^ A - U * mu * y f * n1
      f ^ A)) =
      M * ∑ f, π f * (y f * n1 f ^ A * (d * v f)) - U * ∑ f, π f * (g f * n0 f ^ A * (d * v f)) -
        U * mu * ∑ f, π f * (y f * n1 f ^ A * (d * v f)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [primrecSuccPolynomial, hAsIdealNotMem]
  simp only [mul_assoc] at hsy hsg hidImpl hM hP hQ h2 h3 ⊢
  constructor
  · linear_combination (-(cof * (x0 ^ A * zMod_273))) * hP - cof * (x0 ^ A * (zMod_273 * M)) * hsy +
      q * (cof * (x0 ^ A * (zMod_273 * M))) * h2 + q * zMod_273 * (∏ f, v f) * hidImpl -
      q * (∏ f, b f) * (∏ f, v f) * hDenEqOne - q * hbasisInProof
  · linear_combination hP + M * hsy - U * hQ - U * hsg - U * mu * hsy +
      q * (-M * h2 + U * h3 + U * mu * h2 + (∏ f, v f) * hM)

section genInProof
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {η S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] [CharP S p]
  (y : η → WittVector p S)

private lemma wittVectorMemSubmodule_2 (hn : 0 < n) {c : ℝ} {w : WittVector p S}
    (hw : UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y c w) :
    wittVector_19 p n S w ∈ UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n y c := by
  have h := UniformlyEncardCondition.powMemMul p (PrimeFieldClosure p) n y (hw 0 hn) (p ^ (n - 1))
  rw [wittVectorEqCoeff_2]
  convert h using 2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [Nat.add_sub_cancel, zero_add, pow_one]
  push_cast
  field_simp
  ring

private lemma wittVectorMemSubmodule (w : WittVector p (PrimeFieldClosure p)) :
    wittVector_19 p n S (WittVector.map (algebraMap (PrimeFieldClosure p) S) w) ∈ UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n y 0 := by
  rw [wittVectorEqCoeff_2, WittVector.map_coeff, ← map_pow]
  exact UniformlyEncardCondition.algebraMapMemSubmodule_2 p (PrimeFieldClosure p) n y _

omit [Algebra (PrimeFieldClosure p) S] in
private lemma wittVectorEqEval_2 {γ σ : Type} (c : γ → WittVector p S) (z : σ → WittVector p S)
    (F : MvPolynomial (γ ⊕ σ) ℤ) :
    wittVector_19 p n S (derivationInProof_2 c z F) = eval₂ (Int.castRingHom S)
        (fun a => wittVector_19 p n S (Sum.elim c z a)) F := by
  rw [derivationInProof_2, ← RingHom.comp_apply, comp_eval₂Hom, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

omit [CharP S p] in
private lemma evalMemSubmodule_2 {σ : Type} (v : σ → S) (hvImpl : ∀ a, v a ∈ UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n y 1)
    (F : MvPolynomial σ ℤ) {g : ℕ} (hF : F.totalDegree ≤ g) :
    eval₂ (Int.castRingHom S) v F ∈ UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n y g := by
  have h : eval₂ (Int.castRingHom S) v F = aeval v (map (Int.castRingHom (PrimeFieldClosure p)) F) := by
    rw [aeval_def, eval₂_map]
    congr 1
    exact RingHom.ext_int _ _
  rw [h]
  refine UniformlyEncardCondition.mvPolynomialMemSubmodule p (PrimeFieldClosure p) n y v (fun _ => 1) hvImpl _ fun d hd => ?_
  have hdegImpl : d.degree ≤ g := (le_totalDegree (support_map_subset _ _ hd)).trans hF
  have hw : Finsupp.weight (fun _ : σ => (1 : ℝ)) d = (d.degree : ℝ) := by
    rw [Finsupp.degree_eq_weight_one]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hw]
  exact_mod_cast hdegImpl

omit [CharP S p] in
private lemma prodCoeff {α : Type} (s : Finset α) (f : α → S) {c : ℝ}
    (h : ∀ a ∈ s, f a ∈ UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n y c) :
    ∏ a ∈ s, f a ∈ UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n y (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using UniformlyEncardCondition.submoduleZeroMemMem p (PrimeFieldClosure p) n y
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    convert UniformlyEncardCondition.mulMemAdd p (PrimeFieldClosure p) n y (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)) using 2
    push_cast
    ring

end genInProof

variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]

theorem pMemSubmoduleDep_4 (relativeFormAvoidsCenters : WittTaylorExpansion.PrimeCharPCondition_8) (𝒜 : MvPolynomialLenData γ ι ζ φ μ κ) (n k g : ℕ)
    (den cof : μ → _) (num : μ → _) (hn : 0 < n)
    (hP : ∀ j, XIdentityGetCondition (𝒜.valuationIdentity_6 j) (n * k) 0 (den j) (cof j) (num j))
    (hg : n + k + card φ + card μ ≤ g)
    (hb : ∀ j, Bounded g (den j) ∧ Bounded g (cof j) ∧ ∀ l, Bounded g (num j l))
    (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVectorSubfieldCarrier p) (c : γ → WittVectorSubfieldCarrier p)
    (hc : ∀ a, c' (some a) = c' none * c a)
    (τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × InrInlCarrier ζ φ → ℝ) (s s' : μ → ℝ)
    (hτ : ∀ j, 0 ≤ s j ∧ ∀ f, τ (.inl (.inr (j, .inl (f, 1)))) ≤ s j ∧
      τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' j ∧ ∀ i, τ (.inr (j, some (f, true, i))) ≤ s j)
    (k' : ℕ) (hk' : (g + 2) ^ 20 ≤ k')
    (S : Type) [Field S] [Algebra (PrimeFieldClosure p) S] [CharP S p]
    (x : Pt p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × InrInlCarrier ζ φ) S) (E : WittVector p S)
    (hE : mvPolynomialWittVector p (PrimeFieldClosure p) (x ∘ .inl) (specialize c' (∏ j, rename (algebraMapIdentity_9 j) (den j))) * E = 1)
    (hnum : ∀ l, x (.inr l) = E * mvPolynomialWittVector p (PrimeFieldClosure p) (x ∘ .inl)
      (specialize c' (rename (algebraMapIdentity_9 l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1,
          rename (algebraMapIdentity_9 j) (den j))))
    (t : ι → WittVector p S) (wittVector_116 : WittVector p S)
    (hX : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l)
    (hWittVectorGt : derivationInProof_2 (fun a => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c a)) t 𝒜.D * wittVector_116 = 1)
    (hDs : UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
        o.elim E (x ∘ .inl)) (((g + 2) ^ 8 : ℕ) : ℝ)
      (derivationInProof_2 (fun a => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c a)) t 𝒜.D))
    (hSubfieldMembership : ∀ j f, ∃ v ∈ UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n (fun o :
        Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) => o.elim E (x ∘ .inl)) (((g + 2) ^ 8 : ℕ) : ℝ),
      v * (derivationInProof_2 (fun a => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c a)) t (𝒜.β j f)).coeff
          0 ^ p ^ (n - 1) = 1)
    (j : μ) (q : S) (submoduleSubfield_56 : Submodule (PrimeFieldClosure p) S)
    (hq : ∀ f, q ∈ Submodule.span (PrimeFieldClosure p)
        {(wittVector_116 * derivationInProof_2 (fun a => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c a)) t (𝒜.β j f)).coeff
            0 ^ p ^ (n - 1)} *
        UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n
          (fun i => wittVector_116 * derivationInProof_2 (fun a => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c a)) t (𝒜.z j f i))
              k ⊔ submoduleSubfield_56) :
    ∃ P R : MatrixCoeffCarrier (PrimeFieldClosure p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × InrInlCarrier ζ φ),
      P ∈ submoduleDep p _ _ τ (τ (.inl (.inr (j, .inr 1))) + s' j + (n * k : ℕ) * s j) ∧
          P ∈ submoduleDep p _ _ 1 k' ∧
      R ∈ submoduleDep p _ _ 1 k' ∧
      q ∈ Submodule.span (PrimeFieldClosure p) {ev (PrimeFieldClosure p) _ x P} * UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n
          (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) => o.elim E (x ∘ .inl)) k' ⊔
        submoduleSubfield_56 * UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
            o.elim E (x ∘ .inl)) (((g + 2) ^ 12 : ℕ) : ℝ) ∧
      ev (PrimeFieldClosure p) _ x (P - aevalIdentityInl_2 p (PrimeFieldClosure p) n (.inr (j, .inr 0)) * R) ∈
        submoduleSubfield_56 * UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
            o.elim E (x ∘ .inl)) (((g + 2) ^ 12 : ℕ) : ℝ) := by
  classical
  have hcSImpl : ∀ a, WittVector.map (algebraMap (PrimeFieldClosure p) S) (c' (some a)) =
      WittVector.map (algebraMap (PrimeFieldClosure p) S) (c' none) * WittVector.map (algebraMap (PrimeFieldClosure p) S) (c a) :=
    fun a => by rw [hc a, map_mul]
  let cS : Option γ → WittVector p S := fun a => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c' a)
  let cc : γ → WittVector p S := fun a => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c a)
  let wittVectorInl : μ → LeadInlCarrier ι φ → WittVector p S := fun i w => x (.inl (Sum.map id (fun w => (i, w)) w))
  have hspec : ∀ i (F : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ),
      mvPolynomialWittVector p (PrimeFieldClosure p) (x ∘ .inl) (specialize c' (rename (algebraMapIdentity_9 i) F)) = derivationInProof_2 cS (wittVectorInl i) F := by
    intro i F
    rw [derivationIdentity_4]
    change eval₂ _ _ (rename _ F) = eval₂ _ _ F
    rw [eval₂_rename]
    congr 1
    funext w
    rcases w with a | o | w <;> rfl
  have hspImpl : ∀ (s : Finset μ)
      (F : μ → MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ),
      specialize c' (∏ i ∈ s, F i) = ∏ i ∈ s, specialize c' (F i) := fun s F =>
    map_prod (aeval (R := ℤ) (Sum.elim (fun g => C (c' g)) X)) F s
  have hsmImpl : ∀ F G : MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ,
      specialize c' (F * G) = specialize c' F * specialize c' G := fun F G =>
    map_mul (aeval (R := ℤ) (Sum.elim (fun g => C (c' g)) X)) F G
  have hprodImpl : (∏ i, derivationInProof_2 cS (wittVectorInl i) (den i)) * E = 1 := by
    simpa only [hspImpl, map_prod, hspec] using hE
  set zMod_273 := E * ∏ i ∈ Finset.univ.erase j, derivationInProof_2 cS (wittVectorInl i) (den i) with univErase_22
  have hDenEqOne : derivationInProof_2 cS (wittVectorInl j) (den j) * zMod_273 = 1 := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => derivationInProof_2 cS (wittVectorInl i) (den i))
      (Finset.mem_univ j)] at hprodImpl
    linear_combination hprodImpl
  have hw : ∀ l, x (.inr (j, l)) = zMod_273 * derivationInProof_2 cS (wittVectorInl j) (num j l) := fun l => by
    rw [hnum (j, l)]
    simp only [hsmImpl, hspImpl, map_mul, map_prod, hspec]
    ring
  have hden : IsUnit (derivationInProof_2 cS (wittVectorInl j) (den j)) := IsUnit.of_mul_eq_one _ hDenEqOne
  have hProdEqDerivation : ∀ l, derivationInProof_2 cS (wittVectorInl j) (den j) * x (.inr (j, l)) = derivationInProof_2 cS (wittVectorInl j) (num j l) :=
      fun l => by
    rw [hw l]
    linear_combination derivationInProof_2 cS (wittVectorInl j) (num j l) * hDenEqOne
  obtain ⟨-, hidImpl, hAevalIdentity_6⟩ := (hP j (WittVector p S) cS (wittVectorInl j)).2 cc t 0 hcSImpl (fun l => hX l)
    (by simp [MvPolynomialLenData.valuationIdentity_6, evalDerivation])
  obtain ⟨hz, hM⟩ := (hAevalIdentity_6 hden (fun l => x (.inr (j, l)))).1 hProdEqDerivation
  simp only [MvPolynomialLenData.valuationIdentity_6, evalDerivation, Polynomial.eval₂_C, pow_zero, mul_one] at hidImpl hz hM
  have hR : ∀ f, ∃ subalgebraEnd_3 ∈ submoduleDep p (fun _ : ζ => n) (PrimeFieldClosure p) 1 k, ∃ flipCondition_13 ∈ submoduleSubfield_56,
      q = wittVector_19 p n S (wittVector_116 * derivationInProof_2 cc t (𝒜.β j f)) *
        ev (PrimeFieldClosure p) _ (fun i => wittVector_116 * derivationInProof_2 cc t (𝒜.z j f i)) subalgebraEnd_3 + flipCondition_13 := by
    intro f
    obtain ⟨a, ha, flipCondition_13, hFDivisibility_2, rfl⟩ := Submodule.mem_sup.1 (hq f)
    obtain ⟨z, ⟨subalgebraEnd_3, hSubalgebraEndMembership, rfl⟩, rfl⟩ := Submodule.mem_span_singleton_mul.1 ha
    exact ⟨subalgebraEnd_3, hSubalgebraEndMembership, flipCondition_13, hFDivisibility_2, rfl⟩
  choose R aevalCoeff_5 π hπ hMulLeM using hR
  obtain ⟨P, Q, hPMemSubmoduleDep, hP1, hQ1Impl, hvalImpl⟩ := wittVectorEqCoeff_17 relativeFormAvoidsCenters p n k hn j R aevalCoeff_5 τ (s j) (s' j) (hτ j)
  have hZImpl : ∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) =
      x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * (wittVector_116 * derivationInProof_2 cc t (𝒜.z j f i)) := by
    intro f b i
    have h1 : derivationInProof_2 cc t 𝒜.D * x (.inr (j, some (f, b, i))) =
        x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * derivationInProof_2 cc t (𝒜.z j f i) := hz f b i
    linear_combination wittVector_116 * h1 - x (.inr (j, some (f, b, i))) * hWittVectorGt
  obtain ⟨mvPolynomialInProof_37, hValuationLtOne_3⟩ := hvalImpl S x (fun f i => wittVector_116 * derivationInProof_2 cc t (𝒜.z j f i)) hZImpl
  choose v hvImpl hvb using hSubfieldMembership j
  have hbbImpl : ∀ w : WittVector p S, coeffInProof_14 p n w = wittVector_19 p n S w := fun _ => rfl
  simp only [hbbImpl] at mvPolynomialInProof_37 hValuationLtOne_3
  have hidImpl_2 := congrArg (wittVector_19 p n S) hidImpl
  have hM' := congrArg (wittVector_19 p n S) hM
  simp only [inrInl_2, map_mul, map_pow, map_prod, map_sum, map_add] at hidImpl_2 hM'
  simp only [LeadInlCarrier.polynomialMvPolynomial_5, ite_true, ite_false, Bool.false_eq_true] at hidImpl_2 hM'
  have hde : wittVector_19 p n S (derivationInProof_2 cc t 𝒜.D) * wittVector_19 p n S wittVector_116 = 1 := by rw [← map_mul, hWittVectorGt, map_one]
  have hWittVectorIdentity_20 : wittVector_19 p n S (derivationInProof_2 cS (wittVectorInl j) (den j)) * wittVector_19 p n S zMod_273 = 1 := by
    rw [← map_mul, hDenEqOne, map_one]
  obtain ⟨key1Impl, key2Impl⟩ := qEqCof (A := n * k) (q := q) (d := wittVector_19 p n S (derivationInProof_2 cc t 𝒜.D))
    (e := wittVector_19 p n S wittVector_116) (M := wittVector_19 p n S (x (.inl (.inr (j, .inr 1)))))
    (U := wittVector_19 p n S (x (.inl (.inr (j, .inr 0))))) (mu := wittVector_19 p n S (x (.inr (j, none))))
    (cof := wittVector_19 p n S (derivationInProof_2 cS (wittVectorInl j) (cof j))) (x0 := wittVector_19 p n S (x (.inl (.inl none))))
    (den := wittVector_19 p n S (derivationInProof_2 cS (wittVectorInl j) (den j))) (zMod_273 := wittVector_19 p n S zMod_273)
    (subInProof_4 := ev (PrimeFieldClosure p) _ x P) (elimTraceEnd_5 := ev (PrimeFieldClosure p) _ x Q)
    (y := fun f => wittVector_19 p n S (x (.inl (.inr (j, .inl (f, 2))))))
    (g := fun f => wittVector_19 p n S (x (.inl (.inr (j, .inl (f, 3))))))
    (n0 := fun f => wittVector_19 p n S (x (.inl (.inr (j, .inl (f, 0))))))
    (n1 := fun f => wittVector_19 p n S (x (.inl (.inr (j, .inl (f, 1))))))
    (b := fun f => wittVector_19 p n S (derivationInProof_2 cc t (𝒜.β j f))) (v := v)
    (ρ := fun f => ev (PrimeFieldClosure p) _ (fun i => wittVector_116 * derivationInProof_2 cc t (𝒜.z j f i)) (R f)) (π := π)
    hde hvb hWittVectorIdentity_20 (fun f => by rw [hMulLeM f, map_mul]) hidImpl_2 hM' mvPolynomialInProof_37 hValuationLtOne_3
  set y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S :=
    fun o => o.elim E (x ∘ .inl)
  have hgen : ∀ l, wittVector_19 p n S (x (.inl l)) ∈ UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n y 1 := fun l =>
    wittVectorMemSubmodule_2 y hn (UniformlyEncardCondition.oneMulDepMembership p (PrimeFieldClosure p) n y (some l))
  have hgEImpl : wittVector_19 p n S E ∈ UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n y 1 :=
    wittVectorMemSubmodule_2 y hn (UniformlyEncardCondition.oneMulDepMembership p (PrimeFieldClosure p) n y none)
  have aevalEqEvalEval : ∀ i (F : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ), F.totalDegree ≤ g →
      wittVector_19 p n S (derivationInProof_2 cS (wittVectorInl i) F) ∈ UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n y g := by
    intro i F hF
    rw [wittVectorEqEval_2]
    refine evalMemSubmodule_2 y _ (fun a => ?_) F hF
    rcases a with a | w
    · exact UniformlyEncardCondition.monotoneInProof_3 p (PrimeFieldClosure p) n y zero_le_one (wittVectorMemSubmodule y (c' a))
    · exact hgen _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hμ : ((Finset.univ.erase j).card : ℝ) ≤ card μ := by exact_mod_cast Finset.card_le_univ _
  have hWittVectorEqBy_4 : wittVector_19 p n S zMod_273 ∈ UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n y (1 + card μ * g) := by
    rw [univErase_22, map_mul, map_prod]
    refine UniformlyEncardCondition.monotoneInProof_3 p (PrimeFieldClosure p) n y ?_ (UniformlyEncardCondition.mulMemAdd p (PrimeFieldClosure p) n y hgEImpl
      (prodCoeff y _ _ fun i _ => aevalEqEvalEval i _ (hb i).1.1))
    have := mul_le_mul_of_nonneg_right hμ hg0
    linarith
  obtain ⟨hT, hT2Impl, h12, memComplSingletonIff, hk2Impl⟩ := 
    addLePow_23 (g := g) (n := n) (k := k) (c := card μ) (by omega) (by omega) (by omega) hk'
  have hAdjoinEqTop_2 : (g : ℝ) + ((n * k : ℕ) : ℝ) + (1 + card μ * g) ≤ ((g + 2) ^ 3 : ℕ) := by
    exact_mod_cast hT
  have hPowIdentity_224 : (2 : ℝ) + ((n * k : ℕ) : ℝ) ≤ ((g + 2) ^ 3 : ℕ) := by exact_mod_cast hT2Impl
  have genMulMembership : 2 * (((g + 2) ^ 3 : ℕ) : ℝ) + 2 * (((g + 2) ^ 8 : ℕ) : ℝ) ≤ ((g + 2) ^ 12 : ℕ) := by
    exact_mod_cast h12
  have hLamEqBy_11 : (((g + 2) ^ 3 : ℕ) : ℝ) ≤ k' := by exact_mod_cast memComplSingletonIff
  have rk : ((n * k + 2 : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast hk2Impl
  have hMulEqCastNonneg : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have mono := UniformlyEncardCondition.monotoneInProof_3 p (PrimeFieldClosure p) n y
  have mul := fun {a b : ℝ} {u w : S} (hu : u ∈ UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n y a)
    (hw : w ∈ UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n y b) => UniformlyEncardCondition.mulMemAdd p (PrimeFieldClosure p) n y hu hw
  have hpowImpl := fun (l : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
    UniformlyEncardCondition.powMemMul p (PrimeFieldClosure p) n y (hgen l) (n * k)
  have hd : wittVector_19 p n S (derivationInProof_2 cc t 𝒜.D) ∈ UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n y ((g + 2) ^ 8 : ℕ) :=
    wittVectorMemSubmodule_2 y hn hDs
  have ho : wittVector_19 p n S (derivationInProof_2 cS (wittVectorInl j) (cof j)) * wittVector_19 p n S
      (x (.inl (.inl none))) ^ (n * k) *
      wittVector_19 p n S zMod_273 ∈ UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n y ((g + 2) ^ 3 : ℕ) :=
    mono (by linarith) (mul (mul (aevalEqEvalEval j _ (hb j).2.1.1) (hpowImpl _)) hWittVectorEqBy_4)
  have hmuImpl : wittVector_19 p n S (x (.inr (j, none))) ∈ UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n y ((g + 2) ^ 3 : ℕ) := by
    rw [hw, map_mul]
    exact mono (by linarith) (mul hWittVectorEqBy_4 (aevalEqEvalEval j _ ((hb j).2.2 none).1))
  have finsuppSingle_53 : ∀ a b c : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2), wittVector_19 p n S (x (.inl a)) *
      wittVector_19 p n S (x (.inl b)) * wittVector_19 p n S (x (.inl c)) ^ (n * k) ∈
        UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n y ((g + 2) ^ 3 : ℕ) := fun a b c =>
    mono (by linarith) (mul (mul (hgen a) (hgen b)) (hpowImpl c))
  have hxb : ev (PrimeFieldClosure p) _ x (aevalIdentityInl_2 p (PrimeFieldClosure p) n (.inr (j, .inr 0))) =
      wittVector_19 p n S (x (.inl (.inr (j, .inr 0)))) :=
    coeffIdentity_9 hn x _
  refine ⟨P, Q, hPMemSubmoduleDep, qMemDep hP1 rk, qMemDep hQ1Impl rk, ?_, ?_⟩
  · rw [key1Impl]
    refine add_mem (Submodule.mem_sup_left
        (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _)
      (mono hLamEqBy_11 ho))) (Submodule.mem_sup_right (Submodule.sum_mem _ fun f _ =>
        Submodule.mul_mem_mul (hπ f) ?_))
    have h1 := mul (mul (mul ho (finsuppSingle_53 (.inr (j, .inr 1)) (.inr (j, .inl (f, 2)))
        (.inr (j, .inl (f, 1)))))
      hd) (hvImpl f)
    simp only [mul_assoc] at h1 ⊢
    exact mono (by linarith) h1
  · rw [map_sub, map_mul, hxb, key2Impl]
    refine neg_mem (Submodule.sum_mem _ fun f _ => Submodule.mul_mem_mul (hπ f) ?_)
    have h2 := finsuppSingle_53 (.inr (j, .inr 1)) (.inr (j, .inl (f, 2))) (.inr (j, .inl (f, 1)))
    have h3 := finsuppSingle_53 (.inr (j, .inr 0)) (.inr (j, .inl (f, 3))) (.inr (j, .inl (f, 0)))
    have h4 := mul (mul (mul (hgen (.inr (j, .inr 0))) hmuImpl) (hgen (.inr (j, .inl (f, 2)))))
      (hpowImpl (.inr (j, .inl (f, 1))))
    have h5 : wittVector_19 p n S (x (.inl (.inr (j, .inr 1)))) * wittVector_19 p n S
        (x (.inl (.inr (j, .inl (f, 2))))) *
        wittVector_19 p n S (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) -
        wittVector_19 p n S (x (.inl (.inr (j, .inr 0)))) * wittVector_19 p n S
            (x (.inl (.inr (j, .inl (f, 3))))) *
          wittVector_19 p n S (x (.inl (.inr (j, .inl (f, 0))))) ^ (n * k) -
        wittVector_19 p n S (x (.inl (.inr (j, .inr 0)))) * wittVector_19 p n S (x (.inr (j, none))) *
          wittVector_19 p n S (x (.inl (.inr (j, .inl (f, 2))))) * wittVector_19 p n S
              (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) ∈
        UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n y (2 * ((g + 2) ^ 3 : ℕ)) :=
      sub_mem (sub_mem (mono (by linarith) h2) (mono (by linarith) h3)) (mono (by linarith) h4)
    exact mono (by linarith) (mul (mul hd (hvImpl f)) h5)

end Arithmetic.FixedDegree
