module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition2

@[expose] public section

namespace Corollaries

open Filter Topology

variable {L : PeriodPair}

private theorem powIdentity_994 {g₂ g₃ e₁ e₂ e₃ : ℂ}
    (h₁ : 4 * e₁ ^ 3 - g₂ * e₁ - g₃ = 0) (h₂ : 4 * e₂ ^ 3 - g₂ * e₂ - g₃ = 0)
    (h₃ : 4 * e₃ ^ 3 - g₂ * e₃ - g₃ = 0) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    -2 * (6 * e₁ ^ 2 - g₂ / 2) * (6 * e₂ ^ 2 - g₂ / 2) * (6 * e₃ ^ 2 - g₂ / 2) =
      g₂ ^ 3 - 27 * g₃ ^ 2 := by
  have hg₂ : g₂ = 4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) := by
    have h : (e₁ - e₂) * (4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) - g₂) = 0 := by
      linear_combination h₁ - h₂
    linear_combination -(mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h₁₂)
  have hPeriodPairIdentity_3 : g₂ = 4 * (e₁ ^ 2 + e₁ * e₃ + e₃ ^ 2) := by
    have h : (e₁ - e₃) * (4 * (e₁ ^ 2 + e₁ * e₃ + e₃ ^ 2) - g₂) = 0 := by
      linear_combination h₁ - h₃
    linear_combination -(mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h₁₃)
  have hOneBound_34 : e₃ = -e₁ - e₂ := by
    have h : (e₂ - e₃) * (e₁ + e₂ + e₃) = 0 := by linear_combination (hPeriodPairIdentity_3 - hg₂) / 4
    linear_combination (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h₂₃)
  have hg₃ : g₃ = 4 * e₁ * e₂ * e₃ := by linear_combination -h₁ - e₁ * hg₂ - 4 * e₁ * e₂ * hOneBound_34
  subst hg₃ hg₂ hOneBound_34
  ring

private def LatticeCondition_7 (L : PeriodPair) (t : ℂ) : Prop := t ∉ L.lattice ∧ 2 * t ∈ L.lattice

private theorem LatticeCondition_7.existsCharZeroIsAlgClosed {t : ℂ} (ht : LatticeCondition_7 L t) : LatticeCondition_7 L (-t) :=
  ⟨fun h ↦ ht.1 (by simpa using neg_mem h), by simpa using neg_mem ht.2⟩

private theorem LatticeCondition_7.intermediateFieldGt {s t : ℂ} (hs : LatticeCondition_7 L s) (ht : LatticeCondition_7 L t)
    (hst : LatticeCondition_7 L (s + t)) : LatticeCondition_7 L (s - t) := by
  refine ⟨fun h ↦ hst.1 ?_, ?_⟩
  · rw [show s + t = s - t + 2 * t by ring]
    exact add_mem h ht.2
  · rw [show 2 * (s - t) = 2 * s - 2 * t by ring]
    exact sub_mem hs.2 ht.2

private theorem derivWeierstrassPIdentity_5 {l : ℂ} (hl : l ∈ L.lattice) (z : ℂ) :
    L.derivWeierstrassP (z + l) = L.derivWeierstrassP z :=
  L.derivWeierstrassP_add_coe z ⟨l, hl⟩

private theorem meromorphicOrderAtNonneg_4 (hD : PrimeCharPCondition_78) {w : ℂ} (hw : w ∉ L.lattice) :
    0 ≤ meromorphicOrderAt L.derivWeierstrassP w := by
  by_cases h2 : 2 * w ∈ L.lattice
  · rw [(hD L w).2.1 hw h2]
    exact zero_le_one
  · exact ((hD L w).2.2 h2).ge

private theorem meromorphicOrderAtEqOne (hD : PrimeCharPCondition_78) {w t u : ℂ} (hw : w ∈ L.lattice)
    (ht : LatticeCondition_7 L t) (hu : u = w + t) : meromorphicOrderAt L.derivWeierstrassP u = 1 := by
  subst hu
  refine (hD L (w + t)).2.1 (fun h ↦ ht.1 (by simpa using sub_mem h hw)) ?_
  rw [mul_add, two_mul w]
  exact add_mem (add_mem hw hw) ht.2

private noncomputable def derivWeierstrassPInProof_3 (L : PeriodPair) (a b z : ℂ) : ℂ :=
  L.derivWeierstrassP z * L.derivWeierstrassP (z + a) * L.derivWeierstrassP (z + b) *
    L.derivWeierstrassP (z + (a + b))

private theorem meromorphicAtDerivWeierstrassP (a x : ℂ) :
    MeromorphicAt (fun z ↦ L.derivWeierstrassP (z + a)) x :=
  meromorphicAt_fun_comp_add_const_iff_meromorphicAt.2 (L.meromorphic_derivWeierstrassP _)

private theorem meromorphicInProof_3 (a b : ℂ) :
    Meromorphic (derivWeierstrassPInProof_3 L a b) := fun x ↦
  (((L.meromorphic_derivWeierstrassP x).mul (meromorphicAtDerivWeierstrassP a x)).mul
    (meromorphicAtDerivWeierstrassP b x)).mul (meromorphicAtDerivWeierstrassP (a + b) x)

private theorem meromorphicOrderAtIdentity_2 (a b z : ℂ) :
    meromorphicOrderAt (derivWeierstrassPInProof_3 L a b) z =
      meromorphicOrderAt L.derivWeierstrassP z + meromorphicOrderAt L.derivWeierstrassP (z + a) +
        meromorphicOrderAt L.derivWeierstrassP (z + b) +
          meromorphicOrderAt L.derivWeierstrassP (z + (a + b)) := by
  have hP := L.meromorphic_derivWeierstrassP z
  have hA := meromorphicAtDerivWeierstrassP (L := L) a z
  have hB := meromorphicAtDerivWeierstrassP (L := L) b z
  have hC := meromorphicAtDerivWeierstrassP (L := L) (a + b) z
  rw [show derivWeierstrassPInProof_3 L a b = L.derivWeierstrassP *
      (fun z ↦ L.derivWeierstrassP (z + a)) * (fun z ↦ L.derivWeierstrassP (z + b)) *
        (fun z ↦ L.derivWeierstrassP (z + (a + b))) from rfl,
    meromorphicOrderAt_mul ((hP.mul hA).mul hB) hC,
    meromorphicOrderAt_mul (hP.mul hA) hB, meromorphicOrderAt_mul hP hA,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt]

private theorem meromorphicOrderAtNonneg (hD : PrimeCharPCondition_78) {a b : ℂ}
    (ha : LatticeCondition_7 L a) (hb : LatticeCondition_7 L b) (hab : LatticeCondition_7 L (a + b)) (z : ℂ) :
    0 ≤ meromorphicOrderAt (derivWeierstrassPInProof_3 L a b) z := by
  have hba : LatticeCondition_7 L (b - a) := hb.intermediateFieldGt ha (by rwa [add_comm])
  have hm (w : ℂ) (hw : w ∈ L.lattice) :
      meromorphicOrderAt L.derivWeierstrassP w = ((-3 : ℤ) : WithTop ℤ) := (hD L w).1 hw
  rw [meromorphicOrderAtIdentity_2]
  by_cases h0 : z ∈ L.lattice
  · rw [hm z h0, meromorphicOrderAtEqOne hD h0 ha rfl, meromorphicOrderAtEqOne hD h0 hb rfl,
      meromorphicOrderAtEqOne hD h0 hab rfl]
    norm_cast
  by_cases h1 : z + a ∈ L.lattice
  · rw [hm _ h1, meromorphicOrderAtEqOne hD h1 ha.existsCharZeroIsAlgClosed (by ring : z = z + a + -a),
      meromorphicOrderAtEqOne hD h1 hba (by ring : z + b = z + a + (b - a)),
      meromorphicOrderAtEqOne hD h1 hb (by ring : z + (a + b) = z + a + b)]
    norm_cast
  by_cases h2 : z + b ∈ L.lattice
  · rw [hm _ h2, meromorphicOrderAtEqOne hD h2 hb.existsCharZeroIsAlgClosed (by ring : z = z + b + -b),
      meromorphicOrderAtEqOne hD h2 hba.existsCharZeroIsAlgClosed (by ring : z + a = z + b + -(b - a)),
      meromorphicOrderAtEqOne hD h2 ha (by ring : z + (a + b) = z + b + a)]
    norm_cast
  by_cases h3 : z + (a + b) ∈ L.lattice
  · rw [hm _ h3, meromorphicOrderAtEqOne hD h3 hab.existsCharZeroIsAlgClosed (by ring : z = z + (a + b) + -(a + b)),
      meromorphicOrderAtEqOne hD h3 hb.existsCharZeroIsAlgClosed (by ring : z + a = z + (a + b) + -b),
      meromorphicOrderAtEqOne hD h3 ha.existsCharZeroIsAlgClosed (by ring : z + b = z + (a + b) + -a)]
    norm_cast
  exact add_nonneg (add_nonneg (add_nonneg (meromorphicOrderAtNonneg_4 hD h0) (meromorphicOrderAtNonneg_4 hD h1))
    (meromorphicOrderAtNonneg_4 hD h2)) (meromorphicOrderAtNonneg_4 hD h3)

private theorem weierstrassPEqZero (hH : PeriodPairLatticeCondition_28) {t : ℂ} (ht : LatticeCondition_7 L t) :
    4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃ = 0 := by
  have h := L.derivWeierstrassP_sq t ht.1
  rw [((hH L).2 t ht.1).2 ht.2] at h
  linear_combination -h

private theorem weierstrassPDistinct (hF : PeriodPairLatticeCondition) {s t : ℂ} (hs : LatticeCondition_7 L s)
    (ht : LatticeCondition_7 L t) (hst : s - t ∉ L.lattice) : L.weierstrassP s ≠ L.weierstrassP t := by
  intro h
  rcases (hF L).2 s hs.1 t ht.1 h with h | h
  · exact hst h
  · rw [show s - t = s + t - 2 * t by ring] at hst
    exact hst (sub_mem h ht.2)

private theorem tendstoNeWeierstrassP (hH : PeriodPairLatticeCondition_28) (hP : PeriodPairLatticeCondition_12)
    {t : ℂ} (ht : LatticeCondition_7 L t) :
    Tendsto (fun u ↦ L.derivWeierstrassP (u + t) / u) (𝓝[≠] 0)
      (𝓝 (6 * L.weierstrassP t ^ 2 - L.g₂ / 2)) := by
  refine (hasDerivAt_iff_tendsto_slope_zero.1 (hP L t ht.1).2).congr fun u ↦ ?_
  rw [((hH L).2 t ht.1).2 ht.2, sub_zero, smul_eq_mul, add_comm t u, div_eq_inv_mul]

private theorem tendstoDistinct_6 (hF : PeriodPairLatticeCondition) (hH : PeriodPairLatticeCondition_28)
    (hP : PeriodPairLatticeCondition_12) (hZImpl : PeriodPairTendstoCondition) {a b : ℂ} (ha : LatticeCondition_7 L a)
    (hb : LatticeCondition_7 L b) (hab : LatticeCondition_7 L (a + b)) :
    Tendsto (derivWeierstrassPInProof_3 L a b) (𝓝[≠] 0) (𝓝 (corollariesInProof_11 L)) := by
  have hΔ := powIdentity_994 (weierstrassPEqZero hH ha)
    (weierstrassPEqZero hH hb) (weierstrassPEqZero hH hab)
    (weierstrassPDistinct hF ha hb (by simpa using (hb.intermediateFieldGt ha (by rwa [add_comm])).existsCharZeroIsAlgClosed.1))
    (weierstrassPDistinct hF ha hab (by simpa using hb.existsCharZeroIsAlgClosed.1))
    (weierstrassPDistinct hF hb hab (by simpa using ha.existsCharZeroIsAlgClosed.1))
  have h := ((((hZImpl L).2.mul (tendstoNeWeierstrassP hH hP ha)).mul
    (tendstoNeWeierstrassP hH hP hb)).mul (tendstoNeWeierstrassP hH hP hab))
  rw [hΔ] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [derivWeierstrassPInProof_3]
  field_simp [Set.mem_compl_singleton_iff.1 hu]

theorem latticeConditionMulAdd : CorollariesCondition_37 := by
  intro hF hH hP hZImpl basisInProof_18 hD L a b ha2Impl hb2 ha hb hab z hz
  have hA : LatticeCondition_7 L a := ⟨ha, ha2Impl⟩
  have hB : LatticeCondition_7 L b := ⟨hb, hb2⟩
  have hAB : LatticeCondition_7 L (a + b) := ⟨hab, by rw [mul_add]; exact add_mem ha2Impl hb2⟩
  obtain ⟨c, hc⟩ := basisInProof_18 L (derivWeierstrassPInProof_3 L a b) (fun _ ↦ 1)
    (meromorphicInProof_3 a b) (Meromorphic.const 1)
    (fun l hl w ↦ by
      simp only [derivWeierstrassPInProof_3, add_right_comm w l, derivWeierstrassPIdentity_5 hl])
    (fun _ _ _ ↦ rfl) (fun _ ↦ by simp [meromorphicOrderAt_const])
    (fun w ↦ by
      simpa [meromorphicOrderAt_const] using
        meromorphicOrderAtNonneg hD hA hB hAB w)
  have hc' (w : ℂ) : Tendsto (derivWeierstrassPInProof_3 L a b) (𝓝[≠] w) (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hc w] with u hu
    simp [hu]
  have hz0Impl : z ∉ L.lattice := fun h ↦ hz (by rw [two_mul]; exact add_mem h h)
  have hnot (t : ℂ) (ht : 2 * t ∈ L.lattice) : z + t ∉ L.lattice := fun h ↦ hz (by
    rw [show 2 * z = 2 * (z + t) - 2 * t by ring, two_mul (z + t)]
    exact sub_mem (add_mem h h) ht)
  have hcont (t : ℂ) (ht : 2 * t ∈ L.lattice) :
      ContinuousAt (fun u ↦ L.derivWeierstrassP (u + t)) z :=
    (L.analyticOnNhd_derivWeierstrassP _ (hnot t ht)).continuousAt.comp_of_eq
      (continuousAt_id.add continuousAt_const : ContinuousAt (· + t) z) rfl
  have hf : ContinuousAt (derivWeierstrassPInProof_3 L a b) z :=
    (((L.analyticOnNhd_derivWeierstrassP z hz0Impl).continuousAt.mul (hcont a ha2Impl)).mul
      (hcont b hb2)).mul (hcont (a + b) hAB.2)
  have hcz : derivWeierstrassPInProof_3 L a b z = c :=
    tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds) (hc' z)
  have hCEqCorollaries : c = corollariesInProof_11 L :=
    tendsto_nhds_unique (hc' 0) (tendstoDistinct_6 hF hH hP hZImpl hA hB hAB)
  exact hcz.trans hCEqCorollaries

end Corollaries
