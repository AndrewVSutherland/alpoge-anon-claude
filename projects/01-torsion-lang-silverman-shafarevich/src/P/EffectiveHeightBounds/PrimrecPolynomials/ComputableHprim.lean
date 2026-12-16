module
public import P.EffectiveHeightBounds.PrimrecPolynomials.ComputableComputableCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic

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
  classical
  have := Fintype.ofFinite ι
  have h := grpOverMemSubmoduleDep (p := p) (dep := fun _ : ι => 2) (K := ResidueGeometry.PrimeFieldClosure p)
    (fun _ => by norm_num) (isHomogeneous_X (ResidueGeometry.PrimeFieldClosure p) u)
  exact depIffSupport.2 fun a ha => by rw [depIffSupport_2.1 h a ha]; norm_num

private theorem mvPolynomialInProof_440 {ι : Type} (K Q : ℕ) (hK : 1 ≤ K) {J : ℝ} (hJImpl : 0 ≤ J) (u : ι) :
    CharZeroCondition K Q J (X u : MvPolynomial ι ℤ) := by
  classical
  refine ⟨(totalDegree_X u).le.trans hK, fun m => ?_⟩
  rw [coeff_X]
  split_ifs <;> simpa [intLogHeight] using hJImpl

private theorem arithmeticLeLog {x : ℤ} {N : ℕ} (h : |x| ≤ N) : intLogHeight x ≤ N := by
  have h1 : |(x : ℝ)| ≤ N := by rw [← Int.cast_abs]; exact_mod_cast h
  unfold intLogHeight
  calc Real.log (max 1 |(x : ℝ)|) ≤ max 1 |(x : ℝ)| - 1 :=
        Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
    _ ≤ N := by
      rcases le_total 1 |(x : ℝ)| with h2 | h2
      · rw [max_eq_right h2]; linarith
      · rw [max_eq_left h2]; simp

private theorem hstInProof {ι : Type} [Fintype ι] [DecidableEq ι] {V : DependentEqnMvPolynomialDependent ι}
    {N N' : ℕ} (h : V.CardEqnCondition N) (hN : N ≤ N') : V.CardEqnCondition N' :=
  ⟨h.1.trans hN, fun i => ⟨(h.2.1 i).1.trans hN,
      fun a => ((h.2.1 i).2 a).trans (by exact_mod_cast hN)⟩,
    h.2.2.1.trans hN, fun a => (h.2.2.2 a).trans (by exact_mod_cast hN)⟩

private def arithmeticAbelianHeights_237 (T k₁ : ℕ → ℕ → ℕ) (N : ℕ) : ℕ := N + 1 + T N (N + 1) + k₁ N (N + 1)

private def arithmeticAbelianHeights_281 (C₀ : ℕ → ℕ) (T k₁ : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  (C₀ (arithmeticAbelianHeights_237 T k₁ N) + 1) * (n + 1) + 1

private def arithmeticAbelianHeights_8 (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  N + k' (arithmeticAbelianHeights_237 T k₁ N) (arithmeticAbelianHeights_281 C₀ T k₁ N n) + arithmeticAbelianHeights_281 C₀ T k₁ N n + p₀ N (N + 1) +
    p₁ (arithmeticAbelianHeights_237 T k₁ N) + 2 * N + 2

private def arithmeticAbelianHeights_119 (B : ℕ → ℕ) (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ)
    (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  B (arithmeticAbelianHeights_8 T k₁ p₀ C₀ p₁ k' N n) * (N + 1) + 1

private theorem computableInProof_66 {B : ℕ → ℕ} {T k₁ p₀ k' : ℕ → ℕ → ℕ}
    {C₀ p₁ : ℕ → ℕ} (cBImpl : Computable B) (gam_2 : Computable₂ T) (computableInProof_163 : Computable₂ k₁)
    (computableInProof_167 : Computable₂ p₀) (computableInProof_168 : Computable C₀) (computableInProof_158 : Computable p₁) (computableInProof_146 : Computable₂ k') :
    Computable₂ (arithmeticAbelianHeights_119 B T k₁ p₀ C₀ p₁ k') := by
  have hN : Computable fun q : ℕ × ℕ => q.1 := Computable.fst
  have hn : Computable fun q : ℕ × ℕ => q.2 := Computable.snd
  have hN1 : Computable fun q : ℕ × ℕ => q.1 + 1 := coeffIdentity hN (computableGtC 1)
  have hS : Computable fun q : ℕ × ℕ => arithmeticAbelianHeights_237 T k₁ q.1 :=
    coeffIdentity (coeffIdentity hN1 (gam_2.comp hN hN1)) (computableInProof_163.comp hN hN1)
  have ha : Computable fun q : ℕ × ℕ => arithmeticAbelianHeights_281 C₀ T k₁ q.1 q.2 :=
    coeffIdentity (coeffMemW (coeffIdentity (computableInProof_168.comp hS) (computableGtC 1)) (coeffIdentity hn (computableGtC 1))) (computableGtC 1)
  have hK : Computable fun q : ℕ × ℕ => arithmeticAbelianHeights_8 T k₁ p₀ C₀ p₁ k' q.1 q.2 :=
    coeffIdentity (coeffIdentity (coeffIdentity (coeffIdentity (coeffIdentity (coeffIdentity hN (computableInProof_146.comp hS ha)) ha) (computableInProof_167.comp hN hN1))
      (computableInProof_158.comp hS)) (coeffMemW (computableGtC 2) hN)) (computableGtC 2)
  exact coeffIdentity (coeffMemW (cBImpl.comp hK) hN1) (computableGtC 1)

theorem computableHprim : ComputableComputableCondition_16 := by
  intro B cBImpl placeCarrier_2 argumentInProof_31 computableInProof_172
  obtain ⟨T, k₁, p₀, gam_2, computableInProof_163, computableInProof_167, hJImpl⟩ := argumentInProof_31
  obtain ⟨C₀, p₁, k', computableInProof_168, computableInProof_158, computableInProof_146, hT⟩ := computableInProof_172
  refine ⟨arithmeticAbelianHeights_119 B T k₁ p₀ C₀ p₁ k',
    computableInProof_66 cBImpl gam_2 computableInProof_163 computableInProof_167 computableInProof_168 computableInProof_158 computableInProof_146, ?_⟩
  intro ι _ _ V N k n hprim hV hk hkN J z τ u γ M hJ₀ hτ hz hzu hγ hM hIdealIdentity_13 hMJ hP
  set N' := arithmeticAbelianHeights_237 T k₁ N with hN'
  set a := arithmeticAbelianHeights_281 C₀ T k₁ N n with ha
  set K := arithmeticAbelianHeights_8 T k₁ p₀ C₀ p₁ k' N n with hK
  have hAddIdentity_18 : N' = N + 1 + T N (N + 1) + k₁ N (N + 1) := rfl
  have hAEqAdd_2 : a = (C₀ N' + 1) * (n + 1) + 1 := rfl
  have hLogIdentity_4 : K = N + k' N' a + a + p₀ N (N + 1) + p₁ N' + 2 * N + 2 := rfl
  have hFieldTermLeMul : ((arithmeticAbelianHeights_119 B T k₁ p₀ C₀ p₁ k' N n : ℕ) : ℝ) = (B K : ℝ) * (N + 1) + 1 := by
    simp only [arithmeticAbelianHeights_119, hK]; push_cast; ring
  rw [hFieldTermLeMul] at hJ₀
  have ha0 : 0 < a := by omega
  have hcard : Fintype.card ι ≤ N := hV.1
  have hCardEqBy_18 : Fintype.card V.dependent ≤ N := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ _).trans hcard
  set C : ℝ := (C₀ N' : ℝ) with hC
  have hAddEqBy_20 : C + 1 ≤ a * (1 / (n + 1 : ℝ)) := by
    rw [hAEqAdd_2, mul_one_div, le_div_iff₀ (by positivity)]
    push_cast
    nlinarith
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ B K := Nat.cast_nonneg _
  have hBLeSubmoduleSystem : (B K : ℝ) ≤ J := by nlinarith
  have hMulIdentity_140 : (B K : ℝ) * N ≤ J := by nlinarith
  have hJ1 : 1 ≤ J := by nlinarith
  have hJ0Impl : 0 < J := by linarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hQ := placeCarrier_2 ι V.dependent Unit 2 1 K (by omega) (by omega) (by simp; omega) (by norm_num)
    (by omega) (by omega)
  by_contra hlt
  push Not at hlt
  have toNatInProof_17 : ∀ i, CharZeroCondition K (B K) J (V.eqn i) ∧ eval z (V.eqn i) = 0 := by
    intro i
    refine ⟨⟨(hV.2.1 i).1.trans (by omega), fun m => ?_⟩, hz i⟩
    calc (B K : ℝ) * intLogHeight ((V.eqn i).coeff m) ≤ B K * N :=
          mul_le_mul_of_nonneg_left (arithmeticLeLog ((hV.2.1 i).2 m)) hB0
      _ ≤ J := hMulIdentity_140
  have hByIdentity_144 : intLogHeight (z u) ≤ J / 4 := by
    have := (hτ u).1
    have := (hτ u).2.2
    nlinarith
  have infinitePlaceInProof_41 : a * γ + C + 1 / (K : ℝ) ≤ a * (intLogHeight (z u) / J) := by
    have h1 : γ + 1 / (n + 1 : ℝ) < intLogHeight (z u) / J := by rw [lt_div_iff₀ hJ0Impl]; exact hlt
    have h2 : 1 / (K : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hK1
    have h3 : (a : ℝ) * (γ + 1 / (n + 1 : ℝ)) ≤ a * (intLogHeight (z u) / J) :=
      mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg _)
    nlinarith
  obtain ⟨p, hp, hPDvdM, hKpImpl, mvPolynomialInProof_1019⟩ := hQ J z V.eqn (fun _ _ => X u) (fun _ _ => a) τ
    (fun _ => a * γ + C) M hBLeSubmoduleSystem (fun l => ⟨(hτ l).1, (hτ l).2.2⟩) toNatInProof_17
    (fun j _ => ⟨fun _ => ⟨mvPolynomialInProof_440 K (B K) (by omega) hJ0Impl.le u, show a ≤ K by omega,
        by simpa using hzu, by simpa using hByIdentity_144⟩, fun x y h => (h (Subsingleton.elim x y)).elim,
      by positivity, by simpa using infinitePlaceInProof_41⟩)
    hM (hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ K by omega)) hJ0Impl.le))
  have hComputable_5 : (k : ℝ) ≤ N := by exact_mod_cast hkN
  obtain ⟨P, R, coneInProof_46, aevalCoeff_5, hPMemSubmoduleDep_2, hPz, hPR⟩ := hP p (by omega) hPDvdM
  have hA : P - grpOver p _ _ (X u) * R ∈
      submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) 1 ((N + 1 : ℕ) : ℝ) := by
    refine Submodule.sub_mem _ (depBound_12 (by push_cast; linarith) coneInProof_46) ?_
    exact depBound_12 (by push_cast; linarith) (mulMemDep (depMembership_4 p u) aevalCoeff_5)
  obtain ⟨B', hB', hMatrixIdentity_7⟩ := hJImpl ι V N (N + 1) hprim hV p (by omega) _ hA fun S _ _ x hx => by
    rw [map_sub, hPR S x hx, sub_self]
  have hΔ : ¬ (p : ℤ) ∣ eval z V.Δ := fun h => hPDvdM (h.trans hIdealIdentity_13)
  obtain ⟨P', hP', hHPIdentity_2⟩ := hT ι V N' N (T N (N + 1)) (k₁ N (N + 1))
    (hstInProof hV (by omega)) (by omega) (by omega) (by omega) a ha0 p
    (max_lt (by omega) (by omega)) τ (fun l => ⟨(hτ l).2.1, by linarith [(hτ l).2.2]⟩)
    u γ P R B' (depBound_12 (by exact_mod_cast hkN) coneInProof_46) (depBound_12 (by exact_mod_cast hkN) aevalCoeff_5)
    hPMemSubmoduleDep_2 hB' hMatrixIdentity_7 z hz hΔ hPz
  apply hHPIdentity_2
  apply mvPolynomialInProof_1019
  have hmono := nullBound p (ResidueGeometry.PrimeFieldClosure p) 2 (show k' N' a ≤ K by omega) (V.evalEqZero_4 p) τ
    (γ := fun _ => a * γ + (C₀ N' : ℝ)) (γ' := fun _ => a * γ + C) (fun _ => le_rfl)
    (fun _ (_ : Unit) => grpOver p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) (X u) ^ a) 1 hP'
  simp only [map_X]
  exact hmono

end Arithmetic.AbelianHeights
