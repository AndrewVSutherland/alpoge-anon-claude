import P.PadicFrobeniusMethod.SenTheory.Tower
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PureShimura.AffineHeightInlIdentityCondition.NormedFieldIsUltrametricDistTheory
open IntermediateField IsUltrametricDist
noncomputable section
variable {C : Type} [NormedField C] [IsUltrametricDist C] {K : Subfield C} {p : ℕ} [hp : Fact p.Prime] [IsAlgClosed C] [CharZero C]

open Classical in
theorem linearIndependentMemSubmodule (lt : ‖(p : C)‖ < 1) (hK : ∀ a ∈ K, (‖a‖ < 1 → ‖a‖ ≤ ‖(p : C)‖) ∧ (‖a‖ ≤ 1 → ∃ c ∈ K, ‖a - c ^ p‖ < 1))
    (iso : ∀ σ : C ≃+* C, (∀ a ∈ K, σ a = a) → ∀ a, IsAlgebraic K a → ‖σ a‖ = ‖a‖) {N : Subgroup (subgroupInProof_4 K)} (h : N ∈ submoduleInProof_28 K) :
    ∃ (n : ℕ) (x y : Fin n → C) (α : C), (∀ w, w = α ∨ (∃ i, w = x i ∨ w = y i) →
      w ∈ algebraicClosure K C ∧ (∀ g ∈ N ⊓ (subMemSubmodule K p).ker, g.1 w = w) ∧ ‖w‖ ≤ p) ∧
      (∀ h ∈ (subMemSubmodule K p).ker, ∑ i, x i * h.1 (y i) = if h ∈ N then 1 else 0) ∧
      ∑ᶠ c : (subMemSubmodule K p).ker ⧸ N.subgroupOf (subMemSubmodule K p).ker, c.out.1.1 α = 1 := by
  obtain ⟨n1, n2Impl, -⟩ := normalBound h
  obtain ⟨b, b1Impl, b2Impl, b3Impl⟩ := h
  have ker := iffKer (K := K) (p := p)
  have topEquivFin : (subMemSubmodule K p).ker.Normal := inferInstance
  generalize (subMemSubmodule K p).ker = H at *
  letI := Fintype.ofFinite (H ⧸ N.subgroupOf H)
  obtain ⟨d, hd⟩ : ∃ d, Fintype.card (H ⧸ N.subgroupOf H) = d + 1 := Nat.exists_eq_add_one_of_ne_zero Fintype.card_ne_zero
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.1.one_lt
  obtain ⟨r, tendstoGtAtTop, r1, r2⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ (p : ℝ)⁻¹ ≤ r ^ d := by
    have a := Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ p1) (by positivity : (0 : ℝ) < ((d + 1 : ℕ) : ℝ)⁻¹)
    exact ⟨_, by positivity, a, (Real.rpow_inv_natCast_pow (by positivity) d.succ_ne_zero).symm.trans_le
      (pow_le_pow_of_le_one (by positivity) a.le d.le_succ)⟩
  obtain ⟨y, y0Impl, y1Impl, y2⟩ := aevalDistinct (NormedField.toAbsoluteValue C) K b r hp.1 norm_add_le_max lt hK iso b1Impl r1
  obtain ⟨F, hF⟩ : ∃ F : Subfield C, ∀ w, w ∈ F ↔ w ∈ algebraicClosure K C ∧ ∀ g ∈ N ⊓ H, g.1 w = w :=
    ⟨(algebraicClosure K C).toSubfield ⊓ ⨅ g ∈ N ⊓ H, RingHom.eqLocusField (g.1 : C →+* C) (RingHom.id C), fun w => by
      simp only [Subfield.mem_inf, Subfield.mem_iInf]; rfl⟩
  have fractionRingSubring : y ∈ F := Subfield.closure_le.2 (by
    rintro a ((e | e) | ⟨j, e⟩)
    exacts [(hF a).2 ⟨IntermediateField.algebraMap_mem _ (⟨a, e⟩ : K), fun g _ => g.2.2 a e⟩,
      (hF a).2 ⟨mem_algebraicClosure_iff.2 (b1Impl a e), fun g hg => (b3Impl g).1 hg.1 a e⟩,
      (hF a).2 ⟨mem_algebraicClosure_iff.2 (isAlgebraicInProof_27 e), fun g hg => (ker g).1 hg.2 a j e⟩]) y0Impl
  obtain ⟨Y, hY⟩ : ∃ Y : H ⧸ N.subgroupOf H → C, ∀ h : H, Y h = h.1.1 y := ⟨fun c => c.out.1.1 y, fun h => by
    obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf H) h
    beta_reduce
    rw [e]
    exact congrArg h.1.1 (((hF y).1 fractionRingSubring).2 n.1.1 ⟨n.2, n.1.2⟩)⟩
  have hMap_4 : Y 1 = y := hY 1
  have act : ∀ (h : H) c, h.1.1 (Y c) = Y (h * c) := fun h c => QuotientGroup.induction_on c fun g => by
    rw [← QuotientGroup.mk_mul, hY, hY]; rfl
  have addEqZero_10 : ∀ c c' : H ⧸ N.subgroupOf H, c.out.1.1 (Y c') = Y (c * c') := fun c c' => by rw [act, QuotientGroup.out_eq']
  have sep : ∀ c, c ≠ 1 → r < ‖y - Y c‖ := fun c => QuotientGroup.induction_on c fun g c => by
    rw [hY, norm_sub_rev]
    refine y2 g.1.1 g.1.2.2 ((ker _).1 g.2) (by_contra fun e => c ((QuotientGroup.eq_one_iff g).2 ((b3Impl _).2 fun a ha => ?_)))
    exact by_contra fun n => e ⟨a, ha, n⟩
  have inj : Function.Injective Y := fun c c' e => inv_mul_eq_one.1 (by_contra fun n => (sep _ n).not_ge (by
    rw [← addEqZero_10, ← e, addEqZero_10, inv_mul_cancel, hMap_4, sub_self, norm_zero]; exact tendstoGtAtTop))
  let T := F.toSubring ⊓ idealMvPowerSeries C
  have YT : ∀ c, Y c ∈ T := fun c => QuotientGroup.induction_on c fun g => by
    rw [hY]
    exact ⟨(hF _).2 ⟨mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 ((hF y).1 fractionRingSubring).1).algHom (subgroupInProof_4.vanishingIdealIff g.1).toAlgHom),
      fun n hn => g.1.1.symm_apply_eq.1 (((hF y).1 fractionRingSubring).2 (g.1⁻¹ * n * g.1) ⟨n1.conj_mem' _ hn.1 _, topEquivFin.conj_mem' _ hn.2 _⟩)⟩,
      (g.1.2.1 y).trans_le y1Impl⟩
  have cd : (Finset.univ.erase (1 : H ⧸ N.subgroupOf H)).card = d := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hd]; rfl
  obtain ⟨D, hD⟩ : ∃ D, D = ∏ c ∈ Finset.univ.erase 1, (y - Y c) := ⟨_, rfl⟩
  have D1 : (p : ℝ)⁻¹ ≤ ‖D‖ := r2.trans (by
    rw [hD, norm_prod, ← cd, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => tendstoGtAtTop) fun c hc => (sep c (Finset.ne_of_mem_erase hc)).le)
  have D0Impl : 0 < ‖D‖ := lt_of_lt_of_le (by positivity) D1
  have natDegreeBound : ∀ w ∈ T, w / D ∈ F ∧ ‖w / D‖ ≤ p := fun w hw => ⟨div_mem hw.1 (hD ▸ prod_mem fun c _ => sub_mem fractionRingSubring (YT c).1), by
    rw [norm_div, div_le_iff₀ D0Impl]
    exact le_trans hw.2 ((inv_le_iff_one_le_mul₀' (by positivity)).1 D1)⟩
  have sqrtInProof_4 : y ∈ T := ⟨fractionRingSubring, y1Impl⟩
  refine ⟨d + 1, fun i => (Lagrange.nodal (Finset.univ.erase 1) Y).coeff i / D, fun i => y ^ i.1, y ^ d / D, fun w hw => ?_,
    fun h hh => ?_, ?_⟩
  · rw [← and_assoc, ← hF]
    obtain rfl | ⟨i, rfl | rfl⟩ := hw
    · exact natDegreeBound _ (pow_mem sqrtInProof_4 d)
    · refine natDegreeBound _ ?_
      rw [show Lagrange.nodal (Finset.univ.erase 1) Y = (Lagrange.nodal (Finset.univ.erase 1) fun c => (⟨Y c, YT c⟩ : T)).map
        T.subtype by simp [Lagrange.nodal, Polynomial.map_prod], Polynomial.coeff_map]
      exact Subtype.property _
    · exact ⟨pow_mem fractionRingSubring _, (derivIdealSheafIterate_pow_le y1Impl _).trans p1.le⟩
  · simp only [map_pow, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [Fin.sum_univ_eq_sum_range fun i => (Lagrange.nodal (Finset.univ.erase 1) Y).coeff i * h.1 y ^ i,
      ← Polynomial.eval_eq_sum_range' (by rw [Lagrange.natDegree_nodal, cd]; exact d.lt_succ_self)]
    split_ifs with c
    · rw [((hF y).1 fractionRingSubring).2 h ⟨c, hh⟩, Lagrange.eval_nodal, ← hD, div_self (norm_pos_iff.1 D0Impl)]
    · rw [← hY ⟨h, hh⟩, Lagrange.eval_nodal_at_node (Finset.mem_erase.2 ⟨mt (QuotientGroup.eq_one_iff (N := N.subgroupOf H) ⟨h, hh⟩).1 c,
        Finset.mem_univ _⟩), zero_div]
  · have := Lagrange.coeff_eq_sum (s := Finset.univ) inj.injOn (P := Polynomial.X ^ d) (by
      rw [Polynomial.degree_X_pow, Finset.card_univ, hd]; exact_mod_cast d.lt_succ_self)
    rw [Finset.card_univ, hd, Nat.add_sub_cancel, Polynomial.coeff_X_pow_self] at this
    rw [finsum_eq_sum_of_fintype, this]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hD, ← hMap_4, map_div₀, map_pow, map_prod, addEqZero_10, mul_one, Polynomial.eval_pow, Polynomial.eval_X]
    exact congrArg _ (Finset.prod_equiv (Equiv.mulLeft c) (fun i => by simp) fun i _ => by rw [map_sub, addEqZero_10, addEqZero_10, mul_one]; rfl)

end
end PureShimura.AffineHeightInlIdentityCondition.NormedFieldIsUltrametricDistTheory
