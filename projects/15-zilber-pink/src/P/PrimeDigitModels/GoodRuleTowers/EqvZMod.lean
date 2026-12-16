module

public import P.PrimeDigitModels.GoodRuleTowers.HEIndGt

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (polynomialIdentityEqZMod polynomialIdentityIffCoeff addIdentity_10)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.PrimeCharPCondition_3
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {i j n : ℕ}

def zMod_84 (h : j ≤ n) : ZMod (p ^ n) →+ ZMod (p ^ j) := AddMonoidHom.mk' (lowDigits p j) (polynomialIdentityIdentity_2 h)

theorem surjectiveZMod_2 (h : j ≤ n) : Function.Surjective (zMod_84 (p := p) h) := fun y =>
  (ZMod.ringHom_surjective (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j))) y).imp
    fun x hx => (polynomialIdentityEqZMod h x).trans hx

theorem zModIff_6 (h : j ≤ n) (x : ZMod (p ^ n)) :
    zMod_84 h x = 0 ↔ (p : ZMod (p ^ n)) ^ j ∣ x := by
  rw [← map_zero (zMod_84 (p := p) h)]; exact (polynomialIdentityIffCoeff h x 0).trans (by rw [sub_zero])

theorem polynomialIdentityEqV (h : j ≤ n) (m : ℕ) : lowDigits p j (m : ZMod (p ^ n)) = m := by
  rw [polynomialIdentityEqZMod h, map_natCast]

variable {E E' : MixedSampleSpace → ZMod (p ^ n)}

theorem polynomialIdentity_4 (h : j ≤ n) (hE : IsUniformLocal E) : IsUniformLocal (lowDigits p j ∘ E) := hE.comp (polynomialIdentityZMod h)

theorem polynomialIdentity_8 (h : i ≤ n) (h' : j ≤ n) (hE : IsUniformLocal (pairVariables E E')) :
    IsUniformLocal (pairVariables (lowDigits p i ∘ E) (lowDigits p j ∘ E')) := by
  obtain ⟨h1, h2, h3⟩ := indepIff.1 hE
  exact indepIff.2 ⟨h1.comp (polynomialIdentityZMod h), h2.comp (polynomialIdentityZMod h'),
    h3.mono (fun _ _ e => congrArg (lowDigits p i) e) fun _ _ e => congrArg (lowDigits p j) e⟩

theorem polynomialIdentityIdentity_12 (h : j ≤ n) (E E' : MixedSampleSpace → ZMod (p ^ n)) :
    (lowDigits p j ∘ fun ω => E ω + E' ω) = fun ω => (lowDigits p j ∘ E) ω + (lowDigits p j ∘ E') ω :=
  funext fun _ => polynomialIdentityIdentity_2 h _ _

theorem polynomialIdentityIdentity_25 (h : j ≤ n) (E E' : MixedSampleSpace → ZMod (p ^ n)) :
    (lowDigits p j ∘ fun ω => E ω + (p : ZMod (p ^ n)) * E' ω) =
      fun ω => (lowDigits p j ∘ E) ω + (p : ZMod (p ^ j)) * (lowDigits p j ∘ E') ω := by
  funext ω; simp [polynomialIdentityIdentity_2 h, polynomialIdentityIdentity h, polynomialIdentityEqV h]

variable {x y : PrimePowerFiltrationRule W j}

theorem addIdentity_22 (h : i ≤ j) (h' : j ≤ n) (x : PrimePowerFiltrationRule W i) : (x.up j).up n = x.up n :=
  funext fun _ => congrArg x (funext fun _ => polynomialIdentityIdentity_5 h h' _)

theorem eqvTopEq (h : j ≤ n) (x : PrimePowerFiltrationRule W j) (e : ∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) :
    x.up n E = x.up n E' :=
  congrArg x (funext fun ω => (polynomialIdentityIffCoeff h _ _).2 (e ω))

theorem eqvTop (h : j ≤ n) (hx : IsCenteredEquivariant x) : IsCenteredEquivariant (x.up n) :=
  ⟨hx.eqv.comp (polynomialIdentityZMod h), fun _ hE => hx.isCentered _ (polynomialIdentity_4 h hE)⟩

theorem xLePow_3 (h : j ≤ n) (le : Le x y) : Le (x.up n) (y.up n) := fun E E' hE => by
  simp only [PrimePowerFiltrationRule.up]; rw [polynomialIdentityIdentity_12 h]; exact le _ _ (polynomialIdentity_8 h h hE)

theorem mulIdentity_112 (h : j ≤ n) (hx : ∀ (β : (ZMod (p ^ j))ˣ) E, IsUniformLocal E → x (fun ω => β * E ω) = x E)
    (β : (ZMod (p ^ n))ˣ) (hE : IsUniformLocal E) : x.up n (fun ω => β * E ω) = x.up n E := by
  obtain ⟨u, hu⟩ := isUnitPolynomialIdentity h β.isUnit
  simp only [PrimePowerFiltrationRule.up]; rw [← hx u _ (polynomialIdentity_4 h hE)]
  exact congrArg x (funext fun _ => by simp [polynomialIdentityIdentity h, hu])

theorem addIdentity_77 (h : j ≤ n)
    (hx : ∀ L L', IsUniformLocal (pairVariables L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L')
    (hE : IsUniformLocal (pairVariables E E')) :
    x.up n (fun ω => E ω + p * E' ω) ⊞₂ y.up n E' = x.up n E ⊞₂ y.up n E' := by
  simp only [PrimePowerFiltrationRule.up]; rw [polynomialIdentityIdentity_25 h]; exact hx _ _ (polynomialIdentity_8 h h hE)

theorem labIdentity_4 (h : j ≤ n) (x y : PrimePowerFiltrationRule W j) (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) :
    lab (x.up n) (y.up n) E₁ E₂ = lab x y (lowDigits p j ∘ E₁) (lowDigits p j ∘ E₂) := by
  funext s
  cases s <;> simp only [lab, onePointZMod, onePointZMod_2, PrimePowerFiltrationRule.up]
  congr 2; funext ω; simp only [Function.comp_apply, polynomialIdentityIdentity_2 h, polynomialIdentityIdentity h, polynomialIdentityEqV h]

variable [W.IsDense]

theorem polynomialIdentityComputableGtGt (h : j ≤ n) (hx : Eqv x) {ϱ : ℝ≥0} (le : Le x fun E => ϱ • entropyFiltration W E) :
    Le (x.up n) fun E => ϱ • entropyFiltration W E := fun E E' hE => by
  obtain ⟨h1, -, h3⟩ := indepIff.1 hE
  simp only [PrimePowerFiltrationRule.up]; rw [polynomialIdentityIdentity_12 h]
  exact addIdentity_10 hx le (h1.comp (polynomialIdentityZMod h))
    (h3.mono (fun _ _ e => congrArg (lowDigits p j) e) fun _ _ e => e) (lowDigits p j)

theorem oneSmulEqv (h : j ≤ n) (hx : Eqv x) (le : Le x (entropyFiltration W)) : Le (x.up n) (entropyFiltration W) := by
  simpa using polynomialIdentityComputableGtGt h hx (ϱ := 1) (by simpa using le)

theorem polynomialIdentityIdentity_10 (h : j ≤ n) (hy : Eqv y) (c : ℝ≥0) (hE : IsUniformLocal E) :
    shiftProj W c (y.up n) E = shiftProj W c y (lowDigits p j ∘ E) :=
  hEIndGt (φ := zMod_84 h) (surjectiveZMod_2 h) hy c hE

theorem addIdentity_171 {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j}
    (hG : IsGoodRule D η l j G) (hn : j + 1 ≤ n) {c ϱ : ℝ≥0} (hLamBound_3 : c ≤ ϱ) (hE : IsUniformLocal (pairVariables E E')) :
    projFixedByStabilizer E (c • entropyFiltration W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G.up n E') = c • (lowDigitExtension G).up n E := by
  have hj := Nat.le_of_succ_le hn
  refine (addIdentity_142 (φ := zMod_84 hn) (surjectiveZMod_2 hn) (χ := zMod_84 hj)
    (surjectiveZMod_2 hj) (μ := AddMonoidHom.mulLeft (p : ZMod (p ^ n)))
    (fun x hx => (zModIff_6 hn _).2 ?_) (fun y hy => ?_) hE c
    ((hG.isCenteredEquivariant.eqv.smul ϱ).aevalEqU (polynomialIdentity_4 hj hE.snd))).trans ?_
  · rw [pow_succ']; exact mul_dvd_mul_left _ ((zModIff_6 hj x).1 hx)
  · obtain ⟨k, hk⟩ := (zModIff_6 hn y).1 hy
    exact ⟨_ * k, (zModIff_6 hj _).2 (dvd_mul_right _ _), by simp [hk, pow_succ', mul_assoc]⟩
  · convert hG.addIdentity_122 h hLamBound_3 (polynomialIdentity_8 hn hj hE) using 5
    · rfl
    · funext ω
      show lowDigits p (j + 1) (E ω + (p : ZMod (p ^ n)) * E' ω) = _
      rw [Function.comp_apply, Function.comp_apply, ← polynomialIdentityIdentity_5 (Nat.le_succ j) hn (E' ω), polynomialIdentityEqMul,
        polynomialIdentityIdentity_2 hn, polynomialIdentityIdentity hn, polynomialIdentityEqV hn]
    · rfl

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.PrimeCharPCondition_3
