module
public import P.EffectiveHeightBounds.PrimrecPolynomials.IsPoint

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic

private theorem valueNonneg_15 (x : ℤ) : 0 ≤ intLogHeight x := Real.log_nonneg (le_max_left _ _)

private theorem depBound_12 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : submoduleDep p dep K ω γ ≤ submoduleDep p dep K ω γ' :=
  fun _ hQ => depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

private theorem nullBound (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) (τ : ι → ℝ) {γ γ' : ℕ → ℝ}
    (hγ : ∀ j, γ j ≤ γ' j) (U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n) :
    ∀ j, null p K n k r τ γ U j ≤ null p K n k' r τ γ' U j
  | 0 => le_rfl
  | j + 1 => by
    have hk' : submoduleDep p (fun _ : ι => n) K 1 k ≤ submoduleDep p (fun _ : ι => n) K 1 k' :=
      depBound_12 (by exact_mod_cast hk)
    have h0 : submoduleInProof_15 p K n k r ≤ submoduleInProof_15 p K n k' r := by
      unfold submoduleInProof_15
      exact Submodule.map_mono (inf_le_inf_left _ (depBound_12 (by exact_mod_cast hk)))
    have ih := nullBound p K n hk r τ hγ U j
    simp only [null]
    exact sup_le_sup ih (inf_le_inf (inf_le_inf hk' (depBound_12 (hγ j)))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup le_rfl h0) ih) hk'))

private theorem depMembership_4 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (u : ι) :
    grpOver p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) (X u) ∈
      submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) 1 1 := by
  have := Fintype.ofFinite ι
  classical
  have h := grpOverMemSubmoduleDep (p := p) (dep := fun _ : ι => 2) (K := ResidueGeometry.PrimeFieldClosure p)
    (fun _ => by norm_num) (isHomogeneous_X (ResidueGeometry.PrimeFieldClosure p) u)
  exact depIffSupport.2 fun a ha => by rw [depIffSupport_2.1 h a ha]; norm_num

private theorem mvPolynomialInProof_440 {ι : Type} (K Q : ℕ) (hK : 1 ≤ K) {J : ℝ} (hJImpl : 0 ≤ J) (u : ι) :
    CharZeroCondition K Q J (X u : MvPolynomial ι ℤ) := by
  classical
  refine ⟨(totalDegree_X u).le.trans hK, fun m => ?_⟩
  rw [coeff_X]
  split_ifs <;> simpa [intLogHeight] using hJImpl

theorem maxSuccPos : ArithmeticSubmoduleMatrixCondition_34 := by
  intro placeCarrier_2 argumentInProof_31 computableInProof_172 ι _ _ V k hk η hη
  obtain ⟨T, k₁, p₀, hJImpl⟩ := argumentInProof_31 ι V (k + 1)
  obtain ⟨C₀, p₁, hT⟩ := computableInProof_172 ι V (k + 1) T k₁
  set C : ℝ := max C₀ 0 with hC
  set a : ℕ := ⌈(C + 1) / η⌉₊ + 1 with ha
  have ha0 : 0 < a := Nat.succ_pos _
  have hAddEqBy_20 : C + 1 ≤ a * η := by
    have h1 : (C + 1) / η ≤ a := by
      rw [ha]; push_cast; exact (Nat.le_ceil _).trans (by linarith)
    rwa [div_le_iff₀ hη] at h1
  obtain ⟨k', hk'⟩ := hT a ha0
  set D : ℕ := ∑ i, (V.eqn i).totalDegree with hD
  set K : ℕ := k + k' + a + p₀ + p₁ + Fintype.card ι + Fintype.card V.dependent + D + 2 with hLogIdentity_4
  obtain ⟨J₀', Q, hQ⟩ := placeCarrier_2 ι V.dependent Unit 2 1 K (by omega) (by omega)
    (by simp; omega) (by norm_num) (by omega) (by omega)
  set L : ℝ := ∑ i, ∑ m ∈ (V.eqn i).support, intLogHeight ((V.eqn i).coeff m) with hL
  have hL0Impl : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun m _ => valueNonneg_15 _
  refine ⟨max (max (J₀' : ℝ) (Q * L)) 1, ?_⟩
  intro J z τ u γ M hJ₀ hτ hz hzu hγ hM hIdealIdentity_13 hMJ hP
  have hJ1 : 1 ≤ J := (le_max_right _ _).trans hJ₀
  have hJ0Impl : 0 < J := by linarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  by_contra hlt
  push Not at hlt
  have toNatInProof_17 : ∀ i, CharZeroCondition K Q J (V.eqn i) ∧ eval z (V.eqn i) = 0 := by
    intro i
    refine ⟨⟨?_, fun m => ?_⟩, hz i⟩
    · have : (V.eqn i).totalDegree ≤ D :=
        Finset.single_le_sum (f := fun i => (V.eqn i).totalDegree) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    · have hm : intLogHeight ((V.eqn i).coeff m) ≤ L := by
        by_cases hm : m ∈ (V.eqn i).support
        · calc intLogHeight ((V.eqn i).coeff m) ≤ ∑ m ∈ (V.eqn i).support, intLogHeight ((V.eqn i).coeff m) :=
                Finset.single_le_sum (f := fun m => intLogHeight ((V.eqn i).coeff m))
                  (fun _ _ => valueNonneg_15 _) hm
            _ ≤ L := Finset.single_le_sum
                (f := fun i => ∑ m ∈ (V.eqn i).support, intLogHeight ((V.eqn i).coeff m))
                (fun _ _ => Finset.sum_nonneg fun _ _ => valueNonneg_15 _) (Finset.mem_univ i)
        · rw [notMem_support_iff.1 hm]; simpa [intLogHeight] using hL0Impl
      calc (Q : ℝ) * intLogHeight ((V.eqn i).coeff m) ≤ Q * L :=
            mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
        _ ≤ J := (le_max_right _ _).trans ((le_max_left _ _).trans hJ₀)
  have hByIdentity_144 : intLogHeight (z u) ≤ J / 4 := by
    have := (hτ u).1
    have := (hτ u).2.2
    nlinarith
  have infinitePlaceInProof_41 : a * γ + C + 1 / (K : ℝ) ≤ a * (intLogHeight (z u) / J) := by
    have h1 : γ + η < intLogHeight (z u) / J := by rw [lt_div_iff₀ hJ0Impl]; exact hlt
    have h2 : 1 / (K : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hK1
    have h3 : (a : ℝ) * (γ + η) ≤ a * (intLogHeight (z u) / J) :=
      mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg _)
    nlinarith
  obtain ⟨p, hp, hPDvdM, hKpImpl, mvPolynomialInProof_1019⟩ := hQ J z V.eqn (fun _ _ => X u) (fun _ _ => a) τ
    (fun _ => a * γ + C) M ((le_max_left _ _).trans ((le_max_left _ _).trans hJ₀))
    (fun l => ⟨(hτ l).1, (hτ l).2.2⟩) toNatInProof_17
    (fun j _ => ⟨fun _ => ⟨mvPolynomialInProof_440 K Q (by omega) hJ0Impl.le u, show a ≤ K by omega, by simpa using hzu,
        by simpa using hByIdentity_144⟩, fun x y h => (h (Subsingleton.elim x y)).elim,
      by positivity, by simpa using infinitePlaceInProof_41⟩)
    hM (hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ K by omega)) hJ0Impl.le))
  obtain ⟨P, R, coneInProof_46, aevalCoeff_5, hPMemSubmoduleDep_2, hPz, hPR⟩ := hP p (by omega) hPDvdM
  have hA : P - grpOver p _ _ (X u) * R ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) 1 (k + 1 : ℕ) := by
    refine Submodule.sub_mem _ (depBound_12 (by push_cast; linarith) coneInProof_46) ?_
    exact depBound_12 (by push_cast; linarith) (mulMemDep (depMembership_4 p u) aevalCoeff_5)
  obtain ⟨B, hB, hBeq⟩ := hJImpl p (by omega) _ hA fun S _ _ x hx => by
    rw [map_sub, hPR S x hx, sub_self]
  have hΔ : ¬ (p : ℤ) ∣ eval z V.Δ := fun h => hPDvdM (h.trans hIdealIdentity_13)
  obtain ⟨P', hP', hHPIdentity_2⟩ := hk' p (by omega) τ (fun l => ⟨(hτ l).2.1, by linarith [(hτ l).2.2]⟩)
    u γ P R B (depBound_12 (by push_cast; linarith) coneInProof_46)
    (depBound_12 (by push_cast; linarith) aevalCoeff_5) hPMemSubmoduleDep_2 hB hBeq z hz hΔ hPz
  apply hHPIdentity_2
  apply mvPolynomialInProof_1019
  have hmono := nullBound p (ResidueGeometry.PrimeFieldClosure p) 2 (show k' ≤ K by omega) (V.evalEqZero_4 p) τ
    (γ := fun _ => a * γ + C₀) (γ' := fun _ => a * γ + C)
    (fun _ => by linarith [le_max_left C₀ 0])
    (fun _ (_ : Unit) => grpOver p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) (X u) ^ a) 1 hP'
  simp only [map_X]
  exact hmono

end Arithmetic.AbelianHeights
