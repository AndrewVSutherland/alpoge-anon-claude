import P.ArithmeticMiyaokaYau.SlopeInequalities.CoreCondition2

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module FunctionFieldCurves NumberField DynamicalSetting
open scoped Classical

private theorem instConjActToConjAct {V M submoduleInProof_30 χ L f d castInProof_2 η A' W expAevalIdentity matrixInProof_19 ε ε₁ ε₂ a H hb : ℝ} (hM : 2 ≤ M) (hf : 0 < f) (hfd : f ≤ d)
    (hL : 0 ≤ L) (hasCompactSupportInProof_5 : 0 ≤ castInProof_2) (hH : 0 ≤ H) (hε : 0 < ε) (h1 : 0 < ε₁) (h2 : 0 < ε₂)
    (hη : η = ε₁ * (hb + 1)) (hW : hb ≤ W) (hWa : W ≤ a * (H + 1)) (hLamMembership : expAevalIdentity ≤ matrixInProof_19)
    (e1 : castInProof_2 * ε₁ * a ≤ ε / 3) (e2 : a ≤ M * (ε / 3)) (e3Impl : ε₂ * (ε₁ + castInProof_2) * a ≤ ε / 3) (e4 : ε₂ * castInProof_2 * d ≤ ε)
    (h : V ≤ M * ((submoduleInProof_30 + χ * L) / f + castInProof_2 * η) + A' + (W + expAevalIdentity) + ε₂ * (η + castInProof_2 * (W + L + 1))) :
    V ≤ M * ((submoduleInProof_30 + (χ + ε) * L) / f + ε * H) +
      (M * (castInProof_2 * ε₁ * (a + 1)) + A' + a + matrixInProof_19 + ε₂ * (ε₁ + castInProof_2) * (a + 1)) := by
  have hM0Impl : 0 ≤ M := by linarith
  have b1Impl : η ≤ ε₁ * (a * (H + 1) + 1) := by
    rw [hη]; exact mul_le_mul_of_nonneg_left (by linarith) h1.le
  have b2Impl : castInProof_2 * η ≤ ε / 3 * H + castInProof_2 * ε₁ * (a + 1) := by
    have := mul_le_mul_of_nonneg_left b1Impl hasCompactSupportInProof_5
    have := mul_le_mul_of_nonneg_right e1 hH
    nlinarith
  have b3Impl : M * (castInProof_2 * η) ≤ M * (ε / 3 * H + castInProof_2 * ε₁ * (a + 1)) := mul_le_mul_of_nonneg_left b2Impl hM0Impl
  have b4Impl : W ≤ M * (ε / 3) * H + a := by
    have := mul_le_mul_of_nonneg_right e2 hH
    linarith
  have pointSubmoduleLePow : ε₂ * (η + castInProof_2 * (W + 1)) ≤ M * (ε / 3) * H + ε₂ * (ε₁ + castInProof_2) * (a + 1) := by
    have c1 : castInProof_2 * (W + 1) ≤ castInProof_2 * (a * (H + 1) + 1) := mul_le_mul_of_nonneg_left (by linarith) hasCompactSupportInProof_5
    have c2 : ε₂ * (η + castInProof_2 * (W + 1)) ≤ ε₂ * ((ε₁ + castInProof_2) * (a * (H + 1) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) h2.le
    have c3Impl := mul_le_mul_of_nonneg_right e3Impl hH
    have ofNatCond : ε / 3 * H ≤ M * (ε / 3) * H := by
      have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
      linarith
    nlinarith
  have phiInProof : ε₂ * castInProof_2 * L ≤ M * (ε * L / f) := by
    have c1 : ε₂ * castInProof_2 ≤ ε / f := by
      rw [le_div_iff₀ hf]
      exact (mul_le_mul_of_nonneg_left hfd (by positivity)).trans e4
    have c2 : ε₂ * castInProof_2 * L ≤ ε * L / f := by
      have := mul_le_mul_of_nonneg_right c1 hL
      rwa [div_mul_eq_mul_div] at this
    have : 0 ≤ (M - 1) * (ε * L / f) := mul_nonneg (by linarith) (by positivity)
    linarith
  have phiInProof_2 : (submoduleInProof_30 + (χ + ε) * L) / f = (submoduleInProof_30 + χ * L) / f + ε * L / f := by ring
  rw [phiInProof_2]
  nlinarith

private theorem small {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : ∃ e > 0, e * x ≤ y :=
  ⟨y / (x + 1), by positivity, by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith⟩

theorem coreCondition_33 : CoreCondition_5 := by
  intro pl finsuppAntidiagIffDegree ch core ar g d n ε hg hε
  obtain ⟨n₀, n₁, N₀, A₀, h₀, h₁, hodd, A, completionEqZero⟩ := ar g n hg
  obtain ⟨castInProof_2, hasCompactSupportInProof_5, polynomialPadicAlgCl_2⟩ := core g d N₀ hg
  obtain ⟨ε₁, p1, e1⟩ := small (x := castInProof_2 * |A₀|) (y := ε / 3) (by positivity) (by positivity)
  obtain ⟨ε₂, p2, e2⟩ := small (x := (ε₁ + castInProof_2) * |A₀| + castInProof_2 * d) (y := ε / 3) (by positivity) (by positivity)
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (|A₀| / (ε / 3))
  choose P hP using fun s => finsuppAntidiagIffDegree d s ε₁ p1
  refine ⟨m₀ + 2, fun m hm => ?_⟩
  obtain ⟨A', hc⟩ := polynomialPadicAlgCl_2 m (by omega)
  refine ⟨m ^ 2 / 2 * (castInProof_2 * ε₁ * (|A₀| + 1)) + A' + |A₀| +
    (∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A m s p.1 p.2 ε₂|) + ε₂ * (ε₁ + castInProof_2) * (|A₀| + 1), ?_⟩
  intro F E K _ _ _ _ _ _ _ _ _ C X R N f γ γ' hFE hd hgen hX hR _ hli hspImpl hinf hfin hunImpl
  have hN : N = dim g m := by
    have := finrank_span_eq_card hli
    rw [hspImpl, ((ch K X).1 g m hgen hg (by omega)).1] at this
    simpa using this.symm
  subst hN
  obtain ⟨Y, s, b, e, hsmImpl, algebraMapInProof_147⟩ := completionEqZero F K C hgen
  obtain ⟨p, hp, r, u, hspanImpl, hmo⟩ := hP s F hd b ⟨hsmImpl.branch.inj, hsmImpl.ne, hsmImpl.intermediateFieldAlgebraicNumbers⟩
  have hb0Impl : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hH : 0 ≤ C.H := (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have key := hc F K n C E X Y n₀ n₁ s r b u e R f γ γ' A₀ _ ε₂ _ hFE hd hgen h₀ h₁ hodd (by have := hspanImpl.1; omega)
    (by positivity) hX hsmImpl hmo (algebraMapInProof_147 m (by omega) r p.1 p.2 u hspanImpl ε₂ p2) hR hspImpl ⟨hinf, hfin, hunImpl⟩
  have hE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hm2Impl : (m₀ + 2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m₀ := by positivity
  have hLamMembership : A m s p.1 p.2 ε₂ ≤ ∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A m s p.1 p.2 ε₂| := by
    refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun p => |A m s p.1 p.2 ε₂|)
      (fun _ _ => abs_nonneg _) hp).trans ?_)
    exact Finset.single_le_sum (f := fun s => ∑ p ∈ P s, |A m s p.1 p.2 ε₂|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by have := hsmImpl.card; omega))
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hY : 0 ≤ (R.sum (fun l k => k * dNotMemAdjoin l) + (2 * g - 2) * valuationLtOne_5 F) / finrank ℚ F + castInProof_2 * (ε₁ * (ht b + 1)) :=
    add_nonneg (div_nonneg (add_nonneg (Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _)
      (Real.log_natCast_nonneg _)) (mul_nonneg hχ (pl.plain F).2.2.2.1)) hF.le) (by positivity)
  replace key := key.trans (add_le_add_left (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_right
    (show (m : ℝ) * (m - 1) / 2 ≤ m ^ 2 / 2 by nlinarith) hY) _) _) _)
  have x1 : 0 ≤ ε₂ * (castInProof_2 * d) := by positivity
  have x2Impl : 0 ≤ ε₂ * ((ε₁ + castInProof_2) * |A₀|) := by positivity
  have fin := instConjActToConjAct (M := m ^ 2 / 2) (d := d) (a := |A₀|) (H := C.H) (ε := ε) (by nlinarith) hF
    (by exact_mod_cast hd) (pl.plain F).2.2.2.1 hasCompactSupportInProof_5 hH hε p1 p2 rfl hsmImpl.height
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)) hLamMembership (by linarith)
    (by rw [div_le_iff₀ (by positivity)] at hm₀
        exact hm₀.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)))
    (by linarith) (by linarith) key
  rw [div_le_iff₀' hE] at fin
  exact fin

end Arithmetic.Parshin.PluricanonicalDegree
