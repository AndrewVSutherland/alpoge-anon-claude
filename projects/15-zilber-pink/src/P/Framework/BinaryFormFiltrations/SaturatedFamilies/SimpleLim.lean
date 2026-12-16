module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubmonoidEndToReal

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
namespace OfLeAddMulInfiniteTheory
open submonoidEnd
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : submonoidEnd Λ M}

structure SubmoduleColIdentityCondition (ξ : submonoidEnd Λ M) : Prop where
  fin : (Set.range ξ.step).Finite
  dg : ∀ a, (ξ.step a).ringHomEqSupport ≠ ∞

theorem SubmoduleColIdentityCondition.matrixEqENNReal_2 (h : SubmoduleColIdentityCondition ξ) : ξ.matrixInProof_16 = ENNReal.ofReal (∫ a, (ξ.step a).ringHomEqSupport.toReal) := by
  have hi : Integrable fun a => (ξ.step a).ringHomEqSupport.toReal :=
    L2Filtration.integrableGtStep_3 h.fin (fun S : submonoidEnd_2 Λ M => S.ringHomEqSupport.toReal) (by simp [botIdentity_7]) (by simp [submonoidEndEqZero_2])
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  exact lintegral_congr fun a => (ENNReal.ofReal_toReal (h.dg a)).symm

theorem SubmoduleColIdentityCondition.transNeENNReal (h : SubmoduleColIdentityCondition ξ) : ξ.MatrixSubmonoidEndCondition :=
  h.matrixEqENNReal_2.trans_ne ENNReal.ofReal_ne_top

theorem SubmoduleColIdentityCondition.ioiDegIdentity_5 (h : SubmoduleColIdentityCondition ξ) : TotalDegreeTopCondition N z ξ = L2Filtration.integratedDegree (submonoidEndToReal N z) ξ := by
  unfold submonoidEndToReal
  rw [L2Filtration.ioiDegIdentity_2 h.fin (by simp [submonoidEndEqZero]) (by simp [botIdentity_7]), L2Filtration.ioiDegIdentity_3 h.fin N fun v => submonoidEndEqZero v (z v),
    L2Filtration.ioiDegEqStep h.fin (by simp [botIdentity_7]) (by simp [submonoidEndEqZero_2]), TotalDegreeTopCondition, submonoidEnd.ringHomEqSupport, h.matrixEqENNReal_2,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  rfl

theorem finToFinite {x : submonoidEnd_2 Λ M} (hx : x.ringHomEqSupport ≠ ∞) : SubmoduleColIdentityCondition (L2Filtration.ofLatticeElement x) where
  fin := (Set.toFinite {⊤, x, ⊥}).subset (Set.range_subset_iff.2 fun a => by
    rw [L2Filtration.stepEqBot_2]; split_ifs <;> simp)
  dg a := by rw [L2Filtration.stepEqBot_2]; split_ifs <;> simp [submonoidEndEqZero_2, botIdentity_7, hx]

theorem simpleEq {x : submonoidEnd_2 Λ M} (hx : x.ringHomEqSupport ≠ ∞) : TotalDegreeTopCondition N z (L2Filtration.ofLatticeElement x) = submonoidEndToReal N z x := by
  rw [(finToFinite hx).ioiDegIdentity_5, L2Filtration.stepIocEq (submonoidEndEqZero_3 N z)]

theorem finOfFiniteImage (c : SaturatedFiltration M) (f : ℕ) : SubmoduleColIdentityCondition (c.submonoidEnd_3 Λ f) := by
  classical
  refine ⟨(c.fin.image fun b => if h : b.HasFiniteDegree then submonoidEnd_2.gen Λ f b h else ⊥).subset ?_,
    fun a => submonoidEndDistinct f (c.step a) (c.deg a)⟩
  exact Set.range_subset_iff.2 fun a => ⟨c.step a, ⟨a, rfl⟩, by simp [c.deg a]; rfl⟩

def sublatticeSubmonoidEnd (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Sublattice (submonoidEnd_2 Λ M) where
  carrier := {x | x.ringHomEqSupport ≠ ∞}
  supClosed' _ hx _ hy := (eNNRealAddNeTopNe hx hy).1
  infClosed' _ hx _ hy := (eNNRealAddNeTopNe hx hy).2

theorem SubmoduleColIdentityCondition.box (h : SubmoduleColIdentityCondition ξ) (h' : SubmoduleColIdentityCondition η) :
    SubmoduleColIdentityCondition (ξ ⊞₂ η) ∧ TotalDegreeTopCondition N z ξ + TotalDegreeTopCondition N z η ≤ TotalDegreeTopCondition N z (ξ ⊞₂ η) := by
  obtain ⟨le, mem⟩ := L2Filtration.ioiDegBound (submonoidEndToReal N z) (sublatticeSubmonoidEnd Λ M) (submonoidEndEqZero_3 N z)
    (fun _ ha _ hb => addBound_212 N z ha hb) h.fin h'.fin h.dg h'.dg
  have hb : SubmoduleColIdentityCondition (ξ ⊞₂ η) := ⟨L2Filtration.rangeStep_4 h.fin h'.fin, mem⟩
  rw [h.ioiDegIdentity_5, h'.ioiDegIdentity_5, hb.ioiDegIdentity_5]
  exact ⟨hb, le⟩

theorem SubmoduleColIdentityCondition.valueNonnegPolynomialLe {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') (h : SubmoduleColIdentityCondition ξ) :
    SubmoduleColIdentityCondition (ξ.valueNonnegPolynomialLe d) ∧ TotalDegreeTopCondition N z ξ ≤ TotalDegreeTopCondition N (fun v => d.mapFiltration (z v)) (ξ.valueNonnegPolynomialLe d) := by
  have hb : SubmoduleColIdentityCondition (ξ.valueNonnegPolynomialLe d) := ⟨L2Filtration.rangeStep_6 _ _ _ h.fin,
    fun a => ne_top_of_le_ne_top (h.dg a) (submonoidEnd_2.finGenLe d _)⟩
  rw [h.ioiDegIdentity_5, hb.ioiDegIdentity_5, submonoidEnd.valueNonnegPolynomialLe, L2Filtration.ioiDegIdentity]
  refine ⟨hb, L2Filtration.ioiDegBound_2 h.fin (submonoidEndEqZero_3 N z) ?_ ?_ fun a => submonoidEndBound_5 N z d (h.dg a)⟩
  · rw [L2Filtration.botIdentity_2 _ (submonoidEnd_2.clsIdentitySubmonoidEndEq d), submonoidEndEqZero_3]
  · simp only [submonoidEnd_2.submonoidEndEqTop_3, submonoidEndEqSum, FiniteMassSubmoduleSystem.LaxHom.matrixEq_3]

theorem continuousGtSum : Continuous fun ξ : submonoidEnd Λ M => ∑ v ∈ N, isIntegralToSubring v (z v) ξ :=
  continuous_finsetSum N fun v _ => (LipschitzWith.of_le_add_mul' (radius (z v)) fun ξ η => by
    linarith [subLeDist_5 ξ η v (z v)]).continuous

theorem limTendstoLe {x : ℕ → submonoidEnd Λ M} {low : ℕ → ℝ} {c : ℝ} (hx : Tendsto x atTop (𝓝 ξ))
    (fin : ∀ n, (x n).MatrixSubmonoidEndCondition) (hc : Tendsto low atTop (𝓝 c)) (le : ∀ n, low n ≤ TotalDegreeTopCondition N z (x n)) :
    ξ.MatrixSubmonoidEndCondition ∧ c ≤ TotalDegreeTopCondition N z ξ := by
  have hvImpl := (((continuousGtSum N z).tendsto ξ).comp hx).sub hc
  have valuationLePow : ∀ n, (x n).ringHomEqSupport ≤ ∑ v ∈ N, isIntegralToSubring v (z v) (x n) - low n := fun n => le_sub_comm.1 (le n)
  have h0 := ge_of_tendsto' hvImpl fun n => ENNReal.toReal_nonneg.trans (valuationLePow n)
  have lim : ξ.matrixInProof_16 ≤ ENNReal.ofReal (∑ v ∈ N, isIntegralToSubring v (z v) ξ - c) := by
    refine (matrixLeLiminf ξ x hx).trans ((liminf_le_liminf (Eventually.of_forall fun n => ?_)).trans_eq
      ((ENNReal.tendsto_ofReal hvImpl).liminf_eq))
    rw [← ENNReal.ofReal_toReal (fin n)]
    exact ENNReal.ofReal_le_ofReal (valuationLePow n)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top lim, le_sub_comm.1 (ENNReal.toReal_le_of_le_ofReal h0 lim)⟩

def submonoidEnd_5 (Λ : Frobenius K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (c : SaturatedFiltration M) : ℝ :=
  ∑ v ∈ N, isIntegralToSubring v (z v) (c.submonoidEnd_3 Λ f) - c.ringHomEqSupport / Λ.Q f

theorem subLeSubLeftLe (f : ℕ) (c : SaturatedFiltration M) : submonoidEnd_5 Λ N z f c ≤ TotalDegreeTopCondition N z (c.submonoidEnd_3 Λ f) :=
  sub_le_sub_left (SaturatedFiltration.matrixENNRealLe c f).2 _

theorem tendstoBound_9 (h : ξ.MatrixSubmonoidEndCondition) : ∃ (f : ℕ → ℕ) (c : ℕ → SaturatedFiltration M) (low : ℕ → ℝ),
    Tendsto (fun n => (c n).submonoidEnd_3 Λ (f n)) atTop (𝓝 ξ) ∧ Tendsto low atTop (𝓝 (TotalDegreeTopCondition N z ξ)) ∧
      ∀ n, low n ≤ submonoidEnd_5 Λ N z (f n) (c n) := by
  choose f _hf c hc using fun n : ℕ => distLeAdd_15 ξ h (Nat.one_div_pos_of_nat (n := n) (α := ℝ)) 0
  have hξ := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (hc n).1) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hl := ((((continuousGtSum N z).tendsto ξ).comp hξ).sub_const ξ.ringHomEqSupport).sub
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at hl
  refine ⟨f, c, _, hξ, hl, fun n => ?_⟩
  dsimp [submonoidEnd_5]
  linarith [(hc n).2]

theorem addBound_18 (h : ξ.MatrixSubmonoidEndCondition) (h' : η.MatrixSubmonoidEndCondition) : MatrixSubmonoidEndCondition (ξ ⊞₂ η) ∧ TotalDegreeTopCondition N z ξ + TotalDegreeTopCondition N z η ≤ TotalDegreeTopCondition N z (ξ ⊞₂ η) := by
  obtain ⟨f, c, low, hc, hl, hle⟩ := tendstoBound_9 N z h
  obtain ⟨f', c', optionEquivLeftNeAeval, hc', hl', hle'⟩ := tendstoBound_9 N z h'
  have key := fun n => (finOfFiniteImage (Λ := Λ) (c n) (f n)).box N z (finOfFiniteImage (c' n) (f' n))
  refine limTendstoLe N z (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => distBound _ _ _ _) (by simpa using ((tendsto_iff_dist_tendsto_zero.1 hc).add
      (tendsto_iff_dist_tendsto_zero.1 hc'))))) (fun n => (key n).1.transNeENNReal) (hl.add hl') fun n => ?_
  exact (add_le_add ((hle n).trans (subLeSubLeftLe N z _ _)) ((hle' n).trans (subLeSubLeftLe N z _ _))).trans (key n).2

theorem lowLimLe {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') (h : ξ.MatrixSubmonoidEndCondition) :
    (ξ.valueNonnegPolynomialLe d).MatrixSubmonoidEndCondition ∧ TotalDegreeTopCondition N z ξ ≤ TotalDegreeTopCondition N (fun v => d.mapFiltration (z v)) (ξ.valueNonnegPolynomialLe d) := by
  obtain ⟨f, c, low, hc, hl, hle⟩ := tendstoBound_9 N z h
  have key := fun n => (finOfFiniteImage (Λ := Λ) (c n) (f n)).valueNonnegPolynomialLe N z d
  refine limTendstoLe N _
    (((L2Filtration.lipschitzWithInProof (submonoidEnd_2.valueNonnegPolynomialLe d) (submonoidEnd_2.clsIdentitySubmonoidEndEq d) (submonoidEnd_2.submonoidEndEqTop_3 d)).continuous.tendsto ξ).comp hc)
    (fun n => (key n).1.transNeENNReal) hl fun n => (hle n).trans ((subLeSubLeftLe N z _ _).trans (key n).2)

end OfLeAddMulInfiniteTheory
end BinaryForms
end ArithmeticProofFramework
