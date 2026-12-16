module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.MinConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

private theorem qMemDep_9 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep}
    {γ γ' : ℝ} (h : Q ∈ submoduleDep p dep (ResidueGeometry.PrimeFieldClosure p) 1 γ) (hγ : γ ≤ γ') : Q ∈ submoduleDep p dep (ResidueGeometry.PrimeFieldClosure p) 1 γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 h a ha).trans hγ

private theorem depMembership_4 {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 1 ≤ n)
    (l : ι) : grpOver p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) (X l) ∈ submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) 1 1 := by
  have h := grpOverMemSubmoduleDep (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (dep := fun _ : ι => n) (fun _ => hn)
    (isHomogeneous_X (ResidueGeometry.PrimeFieldClosure p) l)
  exact depIffSupport.2 fun a ha => (depIffSupport_2.1 h a ha).trans_le (by norm_num)

private theorem subfieldMemSubmodule_5 {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype κ] [DecidableEq κ] {n k l : ℕ}
    (hn : 1 ≤ n) (r : Pt p κ (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n)) (j : κ) (hl : 1 ≤ l) (hlk : l ≤ k) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) r (grpOver p (fun _ : κ => n) (ResidueGeometry.PrimeFieldClosure p) (X j)) ^ l ∈
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k r := by
  have h := grpOverMemSubmoduleDep (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (dep := fun _ : κ => n) (fun _ => hn)
    ((isHomogeneous_X (ResidueGeometry.PrimeFieldClosure p) j).pow l)
  refine Submodule.mem_map.2 ⟨grpOver p (fun _ : κ => n) (ResidueGeometry.PrimeFieldClosure p) (X j ^ l), Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine depIffSupport_3.2 fun a ha => ?_
    rw [depIffSupport_2.1 h a ha, one_mul]
    exact_mod_cast hl
  · refine depIffSupport.2 fun a ha => ?_
    rw [depIffSupport_2.1 h a ha, one_mul]
    exact_mod_cast hlk
  · rw [AlgHom.toLinearMap_apply, map_pow, map_pow]

private theorem subfieldEqGrpOver_3 {p : ℕ} [Fact p.Prime] {n R : ℕ} (hn : 1 ≤ n) (F : MvPolynomial (Fin 2) ℤ) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticRothCarrier_2 R => n) (subfieldInProof_19 p n R F)
        (grpOver p (fun _ : ArithmeticRothCarrier_2 R => n) (ResidueGeometry.PrimeFieldClosure p) (X (Sum.inl 1))) =
      grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (X (Sum.inl 1)) -
        grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (X (Sum.inl 3)) *
          grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (X (Sum.inl 4)) := by
  have h0 : 0 < n := hn
  have hrel : subfieldInProof_19 p n R F (Sum.inl 1) =
      aevalIdentity p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (Sum.inl 1) -
        aevalIdentity p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (Sum.inl 3) *
          aevalIdentity p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (Sum.inl 4) := by
    simp [subfieldInProof_19, mvPolynomialInProof_121]
  have hX : (aevalIdentity p (fun _ : ArithmeticRothCarrier_2 R => n) (ResidueGeometry.PrimeFieldClosure p) (Sum.inl 1)).coeff 0 =
      X (⟨(Sum.inl 1, 0), h0⟩ : elimInr fun _ : ArithmeticRothCarrier_2 R => n) := by
    simp only [aevalIdentity, WittVector.coeff_mk, h0, dite_true]
    rfl
  have logHeightLeFinrank : ∀ q : ℕ, ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticRothCarrier_2 R => n) (subfieldInProof_19 p n R F)
      (X (⟨(Sum.inl 1, 0), h0⟩ : elimInr fun _ : ArithmeticRothCarrier_2 R => n) ^ q) =
        WittVector.constantCoeff (subfieldInProof_19 p n R F (Sum.inl 1)) ^ q := fun q =>
    (map_pow _ _ q).trans (congrArg (· ^ q) (depEqCoeff _ _))
  simp only [grpOver, aeval_X]
  rw [hX]
  refine (logHeightLeFinrank _).trans ?_
  rw [hrel, map_sub, map_mul, sub_pow_char_pow, mul_pow]
  rfl

private theorem grpOverMemSubmodule_15 {p : ℕ} [Fact p.Prime] {n k R K : ℕ} (F : MvPolynomial (Fin 2) ℤ)
    {B : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticRothCarrier R => n} (hn : 1 ≤ n) (hKBound_3 : K ≤ k)
    (hB : B ∈ submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 ((k - K : ℕ) : ℝ)) :
    grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (X (Sum.inl 1)) ^ K * B ∈
      (Submodule.span (ResidueGeometry.PrimeFieldClosure p) {grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (X (Sum.inl 3)) ^ K} ⊔
        submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (subfieldInProof_19 p n R F)) * submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 k := by
  set y := grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (X (Sum.inl 1)) with hy
  set a := grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (X (Sum.inl 3)) with ha
  set b := grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (X (Sum.inl 4)) with hb
  set ρ := ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticRothCarrier_2 R => n) (subfieldInProof_19 p n R F)
    (grpOver p (fun _ : ArithmeticRothCarrier_2 R => n) (ResidueGeometry.PrimeFieldClosure p) (X (Sum.inl 1))) with hρ
  have hLamBound_4 : ρ = y - a * b := subfieldEqGrpOver_3 hn F
  have hab : a * b = -ρ + y := by
    rw [hLamBound_4]
    ring
  have hidImpl : y ^ K * B = a ^ K * (b ^ K * B) - ∑ m ∈ Finset.range K,
      ((-1) ^ (m + 1) * (K.choose (m + 1) : ℤ)) • (ρ ^ (m + 1) * (y ^ (K - (m + 1)) * B)) := by
    have h1 : a ^ K * (b ^ K * B) = (-ρ + y) ^ K * B := by rw [← hab, mul_pow, mul_assoc]
    have h2 : ∀ m ∈ Finset.range K, (-ρ) ^ (m + 1) * y ^ (K - (m + 1)) * (K.choose (m + 1) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticRothCarrier R => n) * B =
        ((-1) ^ (m + 1) * (K.choose (m + 1) : ℤ)) • (ρ ^ (m + 1) * (y ^ (K - (m + 1)) * B)) := by
      intro m _
      rw [zsmul_eq_mul]
      push_cast
      ring
    rw [h1, add_pow, Finset.sum_range_succ', add_mul, Finset.sum_mul, ← Finset.sum_congr rfl h2]
    simp
  rw [hidImpl]
  refine Submodule.sub_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
    (qMemDep_9 (mulMemDep (powMemDep (depMembership_4 hn _) K) hB) ?_)) (Submodule.sum_mem _ fun m hm => ?_)
  · rw [mul_one, ← Nat.cast_add]
    exact_mod_cast (by omega : K + (k - K) ≤ k)
  · have hMinpolyIdentity := Finset.mem_range.1 hm
    refine zsmul_mem (Submodule.mul_mem_mul (Submodule.mem_sup_right
      (subfieldMemSubmodule_5 hn (subfieldInProof_19 p n R F) (Sum.inl 1) (by omega) (by omega)))
      (qMemDep_9 (mulMemDep (powMemDep (depMembership_4 hn _) _) hB) ?_)) _
    rw [mul_one, ← Nat.cast_add]
    exact_mod_cast (by omega : K - (m + 1) + (k - K) ≤ k)

theorem mvPolynomialMapX : PrimeMvPolynomialCondition_31 := by
  intro p _ n k R K F B hn hKBound_3 hB
  simp only [MvPolynomial.map_X]
  exact grpOverMemSubmodule_15 F hn hKBound_3 hB

end Arithmetic.Roth
