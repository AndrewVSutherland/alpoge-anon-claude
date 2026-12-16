import P.AbcPolynomialMethod.NullSpaceVanishing.EvalDistinctCardCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import P.AbcPolynomialMethod.WittCoordinatePolynomials.EvalEqZero
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

section chain
variable {ι κ φ : Type} {n s k : ℕ}

theorem nullIdentity_2 (p : ℕ) [Fact p.Prime] (r : Pt p κ (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n) (j : ℕ) :
    null p (ResidueGeometry.PrimeFieldClosure p) n k r τ γ U (j + 1) = null p (ResidueGeometry.PrimeFieldClosure p) n k r τ γ U j ⊔ submoduleSubfield_8 p n k r τ γ U j :=
  rfl

theorem nullNeSubfield (p : ℕ) [Fact p.Prime] (r : Pt p κ (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n) (w : Pt p ι (ResidueGeometry.PrimeFieldClosure p)) :
    ∀ (j : ℕ) (F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n), F ∈ null p (ResidueGeometry.PrimeFieldClosure p) n k r τ γ U j →
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ submoduleSubfield_8 p n k r τ γ U i, ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) w G ≠ 0
  | 0, F, hF, hNeInProof => by
    have h0 : F = 0 := (Submodule.mem_bot _).1 hF
    exact (hNeInProof (by rw [h0, map_zero])).elim
  | j + 1, F, hF, hNeInProof => by
    rw [nullIdentity_2] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases hb0Impl : ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) w b = 0
    · have ha0 : ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) w a ≠ 0 := by
        intro h; exact hNeInProof (by rw [map_add, h, hb0Impl, add_zero])
      obtain ⟨i, hi, G, hG, hG0Impl⟩ := nullNeSubfield p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, hG0Impl⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, hb0Impl⟩

theorem subfieldWittVector (p : ℕ) [Fact p.Prime] (y : subgroupInProof ι κ φ s → ℤ) (z : ι → ℤ)
    (h : ∀ m, y (.inl m) ≡ z m [ZMOD (p : ℤ) ^ n]) (F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n) :
    ev (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ n s) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) y) (supIdentity (κ := κ) (φ := φ) (s := s) p n F) =
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) F := by
  unfold supIdentity ev
  rw [MvPolynomial.aeval_rename]
  congr 1
  congr 1
  funext v
  have ht := wittVectorIdentity_5 (p := p) (S := ResidueGeometry.PrimeFieldClosure p) (ι := Unit) (z := fun _ => y (.inl v.1.1))
    (z' := fun _ => z v.1.1) (l := ()) (n := n) (h v.1.1)
  exact DepWittVectorTheory.wittVectorIffCoeff.1 ht v.1.2 v.2

private theorem addBound_32 (hn : 0 < n) (l : subgroupInProof ι κ φ s) : subgroupInProof_11 ι κ φ n s l ≤ n := by
  rcases l with m | c | castGt | maxScaledMinorRatio | u
  all_goals first | exact le_rfl | exact hn

end chain

section constants
private theorem valueNonneg_52 (k s j : ℕ) : 0 ≤ mvPolynomialBound k s j := by
  unfold mvPolynomialBound mvPolynomialGt eCImpl
  split_ifs
  · exact le_rfl
  · positivity

theorem valueNonneg_99 (k : ℕ) : 0 ≤ eCImpl k := by
  unfold eCImpl; positivity

theorem intermediateFieldBound_3 {k s : ℕ} (hθ : 0 < intermediateFieldInProof_2 k s) (j : ℕ) : intermediateFieldInProof_2 k s ≤ intermediateFieldIoc k s j := by
  unfold intermediateFieldIoc
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)

theorem intermediateFieldBound_2 (k s j : ℕ) : intermediateFieldInProof_2 k s ≤ intermediateFieldIoc_2 k s j := by
  unfold intermediateFieldIoc_2
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => valueNonneg_52 k s i))
  unfold mvPolynomialGt; positivity

theorem unfoldDivLeDivOfNonnegRightLe {k s i j : ℕ} (hij : i ≤ j) : arithmeticConstantTuple k s i ≤ arithmeticConstantTuple k s j := by
  unfold arithmeticConstantTuple
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (valueNonneg_52 k s 1) (valueNonneg_99 k))
  refine pow_le_pow_right₀ ?_ (by omega)
  have : 0 ≤ (k : ℝ) ^ 2 / (3 * eCImpl k) := div_nonneg (sq_nonneg _) (by have := valueNonneg_99 k; positivity)
  linarith

private theorem arithmeticConstantTupleLt (k : ℕ) : (0 : ℝ) < constantSizeC k := by
  unfold constantSizeC; positivity
end constants

section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem univMemFilter (hs : 0 < s) : subgroupInProof_10 (ι := ι) (φ := φ) κ (⟨s - 1, by omega⟩ : Fin s) = Finset.univ := by
  ext l
  simp only [subgroupInProof_10, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases l with m | c | castGt | maxScaledMinorRatio | u
  · trivial
  · trivial
  · trivial
  · exact Fin.le_iff_val_le_val.2 (by have := maxScaledMinorRatio.1.isLt; simp only; omega)
  · trivial


theorem cardLePow_7 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : n ≤ k) (hs : s ≤ k) : Fintype.card (elimInr (subgroupInProof_11 ι κ φ n s)) ≤ (4 * k ^ 2 + 2 * k + 1) * k := by
  have e : elimInr (subgroupInProof_11 ι κ φ n s) ≃ Σ l, Fin (subgroupInProof_11 ι κ φ n s l) :=
    { toFun := fun v => ⟨v.1.1, ⟨v.1.2, v.2⟩⟩
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => Fintype.card_fin _)) ?_
  simp only [Fintype.sum_sum_type, subgroupInProof_11, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul, Fintype.card_unit, mul_one, Fintype.card_sum]
  have h1 := Nat.mul_le_mul hι hn
  have h2 := Nat.mul_le_mul hκ hn
  have h3 := Nat.mul_le_mul hs hφ
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul hs hι) hn
  have h5 : k * k ≤ k * k * k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ h
  nlinarith

theorem finrankPos_2 {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {N : ℝ}
    (hN : 0 < N) : 0 < Module.finrank (ResidueGeometry.PrimeFieldClosure p) (DualSubmoduleDepCarrier p dep (ResidueGeometry.PrimeFieldClosure p) N) := by
  rw [Subspace.dual_finrank_eq]
  have h1 : (1 : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep) ∈ submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N := by
    rw [depIffSupport_4]
    intro a ha
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simpa [asIdealEqP] using hN
  exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨1, h1⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩

theorem rMemSubmoduleDep {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type} [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : idealMvPowerSeries K dep} (hR : R ∈ submoduleDep_6 p dep K 1 (θ * N)) :
    R ∈ submoduleDep p dep K (valuationLtOne_2 T) (μ * N) ∧ R ∈ submoduleDep p dep K 1 (μ * N) := by
  have hMulEqMulLeMulOfNonnegRight_4 : θ * N ≤ μ * N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [depIffSupport]
    intro a ha
    have h1 : asIdealEqP p (valuationLtOne_2 T) a ≤ asIdealEqP p 1 a :=
      supportIdentitySumLeSumLe (fun l => by unfold valuationLtOne_2; split_ifs <;> simp) a
    linarith [(depIffSupport_4.1 hR) a ha]
  · rw [depIffSupport]
    intro a ha
    linarith [(depIffSupport_4.1 hR) a ha]
end count

section htdefLeTrans
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem inrInl_35 (p : ℕ) [Fact p.Prime] (hn : 0 < n) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (y' : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℤ)
    (hc : CoreCondition p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u)) (i j : Fin s) (hij : i ≤ j) :
    ∀ l ∈ subgroupInProof_10 κ i, y' (.inr (.inl i)) l ≡ y' (.inr (.inl j)) l [ZMOD (p : ℤ) ^ subgroupInProof_11 ι κ φ n s l] := by
  intro l hl
  have key : eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl i)) l = eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl j)) l := by
    rcases l with m | c | castGt | ⟨j', m⟩ | w
    · rfl
    · rfl
    · rfl
    · simp only [subgroupInProof_10, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [eisensteinSeriesUpperHalfPlane, hl, le_trans hl hij]
    · rfl
  have h := (hc (.inr (.inl i)) l).trans (key ▸ (hc (.inr (.inl j)) l).symm)
  exact Int.ModEq.of_dvd (pow_dvd_pow _ (addBound_32 hn l)) h

theorem hcongInProof : EvalDistinctCardCondition := by
  intro h1 lamInProof_79 h1f h2 h9Impl h10Impl h11Impl ι κ φ _ _ _ n s k hι hκ hφ hn0Impl hnk hsk z ρ u g τ γ x p _ N y' dp dq hρ hu hp hN
    hPowBound_4 hcong hdpImpl hMatrixBound hOneBound_44 elimSym_2 F hF
  by_contra hNeInProof
  obtain ⟨i, hi, G, hG, hG0Impl⟩ := nullNeSubfield p _ τ γ _ _ s F hF hNeInProof
  have hs : 0 < s := by omega
  have hk : 1 ≤ k := by omega
  obtain ⟨hCountIdentity, hθ, -, hLeIffValLeVal_2, -, hPowEqBy_19, -⟩ := h11Impl k s hk hsk
  have hNpos : 0 < N := lt_of_lt_of_le (arithmeticConstantTupleLt k) hN
  let i' : Fin s := ⟨i, hi⟩
  let L : Fin s := ⟨s - 1, by omega⟩
  have hiL : i' ≤ L := Fin.le_iff_val_le_val.2 (by simp only [i', L]; omega)
  have hLeIffValLeVal := h9Impl ι κ φ n s k hι hκ hφ hn0Impl hnk hsk z ρ u g τ γ x p N y' elimSym_2 (fun c => (hρ c).1) hu hp hN hPowBound_4
    hcong i' (fun _ => G) (fun _ => hG)
  have logHeightLeFinrank : ev (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ n s) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) (y' (.inr (.inl L))))
      (∏ _a : Fin (maxInProof_6 k s (i' + 1) N), supIdentity (κ := κ) (φ := φ) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [subfieldWittVector p (y' (.inr (.inl L))) z (fun m => hcong (.inr (.inl L)) (.inl m)) G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ hG0Impl
  have hE := lamInProof_79 p (subgroupInProof_11 ι κ φ n s) N y' (.inr (.inl L)) (intermediateFieldInProof_2 k s) (subgroupElim κ n x i')
    (∏ _a : Fin (maxInProof_6 k s (i' + 1) N), supIdentity (κ := κ) (φ := φ) (s := s) p n G) logHeightLeFinrank hθ
    (fun R hR => hLeIffValLeVal R
      (rMemSubmoduleDep p _ (subgroupInProof_10 (ι := ι) (φ := φ) κ i') hNpos.le (intermediateFieldBound_3 hθ _) hR).1
      (rMemSubmoduleDep p _ (subgroupInProof_10 (ι := ι) (φ := φ) κ i') hNpos.le (intermediateFieldBound_2 k s _) hR).2)
  have hL : (submoduleInProof_6.atom (IhCases.t (.inr (.inl L)) Finset.univ (intermediateFieldInProof_2 k s)) :
      submoduleInProof_6 (IhCases (subgroupInProof ι κ φ s) (elimInProof_6 ι s (traceEnd ι n s k)))) = submoduleSubgroup_2 κ n L := by
    simp only [submoduleSubgroup_2, L, univMemFilter hs]
  rw [hL] at hE
  have hAddNonneg_4 := h10Impl h1 h1f h2 h11Impl ι κ φ n s k hι hκ hφ hn0Impl hnk hsk z ρ u x p N y' dp dq hρ hu hp hN hPowBound_4 hcong
    hdpImpl hMatrixBound hOneBound_44 i'
  have hMem_22 : submoduleSubmodule_3 p (subgroupInProof_11 ι κ φ n s) N y' (submoduleSubgroup_2 κ n i') ≤ submoduleSubmodule_3 p (subgroupInProof_11 ι κ φ n s) N y' (submoduleSubgroup_2 κ n L) := by
    have hsub : subgroupInProof_10 (ι := ι) (φ := φ) κ i' ⊆ subgroupInProof_10 (ι := ι) (φ := φ) κ L := by
      rw [show subgroupInProof_10 (ι := ι) (φ := φ) κ L = Finset.univ from univMemFilter hs]; exact Finset.subset_univ _
    have hInrIdentity_21 := h1f p (subgroupInProof_11 ι κ φ n s) (y' (.inr (.inl i'))) (y' (.inr (.inl L))) (subgroupInProof_10 (ι := ι) (φ := φ) κ i') (subgroupInProof_10 (ι := ι) (φ := φ) κ L)
      (intermediateFieldInProof_2 k s * N) (inrInl_35 p hn0Impl z ρ u y' hcong i' L hiL) hsub
    exact fun Q hQ => hInrIdentity_21 hQ
  have hcomapImpl := h1 p (subgroupInProof_11 ι κ φ n s) N y' (submoduleSubgroup_2 κ n L) (submoduleSubgroup_2 κ n i') (subgroupElim κ n x i')
  have hzeroImpl := hcomapImpl.2.2.2.2.1 hMem_22
  have htriImpl := hcomapImpl.2.2.2.2.2.1
  have hcard := cardLePow_7 (ι := ι) (κ := κ) (φ := φ) hι hκ hφ hnk hsk
  have hb : (Fintype.card (elimInr (subgroupInProof_11 ι κ φ n s)) : ℝ) ≤ N :=
    (Nat.cast_le.2 (hcard.trans hPowEqBy_19)).trans hN
  have hR := cardLeFinrank_2 (p := p) (dep := subgroupInProof_11 ι κ φ n s) (K := ResidueGeometry.PrimeFieldClosure p) hθ hNpos hb
  have hD := finrankPos_2 p (subgroupInProof_11 ι κ φ n s) hNpos
  have hlowImpl : (intermediateFieldInProof_2 k s / 2) ^ Fintype.card (elimInr (subgroupInProof_11 ι κ φ n s)) ≤
      (Module.finrank (ResidueGeometry.PrimeFieldClosure p) (submoduleDep_6 p (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) 1 (intermediateFieldInProof_2 k s * N)) : ℝ) /
        Module.finrank (ResidueGeometry.PrimeFieldClosure p) (DualSubmoduleDepCarrier p (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) N) :=
    (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have hOneLeExp : intermediateFieldInProof_2 k s / 2 ≤ 1 := by linarith [intermediateFieldBound_2 k s 0]
  have hpowImpl : (intermediateFieldInProof_2 k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) ≤ (intermediateFieldInProof_2 k s / 2) ^ Fintype.card (elimInr (subgroupInProof_11 ι κ φ n s)) :=
    pow_le_pow_of_le_one (by positivity) hOneLeExp hcard
  have bInProof_3 : arithmeticConstantTuple k s (i' : ℕ) / (constantSizeC k : ℝ) ≤ arithmeticConstantTuple k s s / (constantSizeC k : ℝ) :=
    div_le_div_of_nonneg_right (unfoldDivLeDivOfNonnegRightLe (by simp only [i']; omega)) (arithmeticConstantTupleLt k).le
  linarith
end htdefLeTrans

end Arithmetic.ConstantTuple
