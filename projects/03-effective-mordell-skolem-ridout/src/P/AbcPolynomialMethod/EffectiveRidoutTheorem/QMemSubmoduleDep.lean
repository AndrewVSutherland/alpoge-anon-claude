module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.MinConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

private theorem pMemSubmoduleDep_6 {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [CommRing K] {n : ℕ} {Q : idealMvPowerSeries K (fun _ : ι => n)} {x : ℕ}
    (h : Q ∈ (depInProof_4 p (fun _ : ι => n) K n Finset.univ).F x) :
    Q ∈ submoduleDep p (fun _ : ι => n) K 1 ((x : ℝ) * p / (p : ℝ) ^ n) := by
  refine depIffSupport.2 fun a ha => ?_
  have h1 := (WittVectorDegrees.mvPolynomialIffSupport.1 h) a ha
  rw [WittVectorDegrees.finsuppIdentity_2 (w := depInProof_3 p n (Finset.univ : Finset ι))] at h1
  have h2 : (Finsupp.weight (depInProof_3 p n (Finset.univ : Finset ι)) a : ℝ) ≤ x := by exact_mod_cast h1
  have h3 := finsuppEqPow (p := p) (dep := fun _ : ι => n) (n := n) (fun _ => le_rfl) Finset.univ a
  have hi : valuationLtOne_2 (Finset.univ : Finset ι) = 1 := by funext l; simp [valuationLtOne_2]
  rw [hi] at h3
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
  have hp0 : (0 : ℝ) ≤ p := by positivity
  rw [le_div_iff₀ hp, ← h3]
  exact mul_le_mul_of_nonneg_right h2 hp0

private theorem depSubfield {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [CommRing K] (n : ℕ) (l : ι) (i : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => n) K n Finset.univ) 1 i (aevalIdentity p (fun _ : ι => n) K l) := by
  have h := depMembership_3 (p := p) (dep := fun _ : ι => n) (K := K) (n := n) Finset.univ l i
  simpa using h

theorem aevalIdentityMemSubmoduleDep_2 {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [CommRing K] (n : ℕ) (l l' : ι) (e i : ℕ) :
    ((aevalIdentity p (fun _ : ι => n) K l) ^ e * aevalIdentity p (fun _ : ι => n) K l').coeff i ∈
      submoduleDep p (fun _ : ι => n) K 1 (((e : ℝ) + 1) * (p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
  have hx := (((depSubfield (K := K) (p := p) n l i).pow e).mul (depSubfield (K := K) (p := p) n l' i)) i le_rfl
  have he : ((e : ℤ) * 1 + 1) * (p : ℤ) ^ i = (((e + 1) * p ^ i : ℕ) : ℤ) := by push_cast; ring
  rw [he] at hx
  convert pMemSubmoduleDep_6 hx using 2
  push_cast; ring

theorem aevalIdentityMemSubmoduleDep {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : Type} [CommRing K] (n : ℕ) (l₀ l l' : ι) (e i : ℕ) :
    (aevalIdentity p (fun _ : ι => n) K l₀ - (aevalIdentity p (fun _ : ι => n) K l) ^ e * aevalIdentity p (fun _ : ι => n) K l').coeff i ∈
      submoduleDep p (fun _ : ι => n) K 1 (((e : ℝ) + 1) * (p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
  have hW := ((depSubfield (K := K) (p := p) n l i).pow e).mul (depSubfield (K := K) (p := p) n l' i)
  have h0 := (depSubfield (K := K) (p := p) n l₀ i).mono (WittVectorDegrees.monotoneMvPolynomial _)
    (show (1 : ℤ) ≤ (e : ℤ) * 1 + 1 by omega)
  have hx := (h0.add hW.existsCharZeroIsAlgClosed) i le_rfl
  rw [← sub_eq_add_neg] at hx
  have he : ((e : ℤ) * 1 + 1) * (p : ℤ) ^ i = (((e + 1) * p ^ i : ℕ) : ℤ) := by push_cast; ring
  rw [he] at hx
  convert pMemSubmoduleDep_6 hx using 2
  push_cast; ring

theorem qMemSubmoduleDep_16 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l) {a : ProjectiveVarietiesCondition dep} {Q : idealMvPowerSeries K dep} {γ : ℝ}
    (h : monomial a 1 * Q ∈ submoduleDep p dep K ω γ) : Q ∈ submoduleDep p dep K ω γ := by
  refine depIffSupport.2 fun b hb => ?_
  have hab : a + b ∈ (monomial a 1 * Q).support := by
    rw [mem_support_iff, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 hb
  have h1 := depIffSupport.1 h _ hab
  rw [mLeAdd (p := p)] at h1
  linarith [degreeNonneg (p := p) hω a]

end Arithmetic.Roth
