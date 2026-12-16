module

public import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.UltrafilterFlat
public import P.Framework.GaussianModelRealization.PartitionPaths.UniformSampleSplitting
import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.EventuallyCurryIffTendstoNhds
import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.LogBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ}

section context
open ArbitraryCatTheory
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ']

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
private theorem isAdmissibleInProof_3 {Q : PartitionPath BinaryIndex → Prop} {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'}
    (hs : s.IsAdmissible Q) (hs' : s'.IsAdmissible Q) : (s.directSum s').IsAdmissible Q :=
  HsNeIffTheory.isAdmissibleInProof_3 hs hs'

private theorem localAevalIff (hE : ∀ a ∈ E, 0 < a) : LocalImpl I E PartitionPath.zero :=
  ⟨⟨⟨∅, ElimCondition.aevalIff_6⟩, fun t ht => by simp [ElimCondition.aevalIffEqBot, ht]⟩,
    ElimCondition.monoFinite ElimCondition.aevalIff_6 (empty_subset I), hE,
    fun s t hs hst _ => by simp [ElimCondition.aevalIffEqBot, hs.not_ge, (hs.trans_le hst).not_ge]⟩

private theorem aevalIffEqX_2 (x : PartitionPath BinaryIndex) : x.add PartitionPath.zero = x := by
  funext t
  by_cases ht : t ≤ 0 <;> simp [PartitionPath.add, ElimCondition.aevalIffEqBot, ht]

private theorem FlatVleftIntegralUltrafilterData.vleftIdentity_8 (Φ : FlatVleftIntegralUltrafilterData F I E) (p : ℕ × ℕ) : InlVleftCondition (Φ.Φ p) p.2 p.1 := by
  intro S hS
  have : Nonempty S := ⟨⟨_, hS⟩⟩
  exact (Φ.aevalIdentityIdentity_6 p S).trans (F.vleftIdentity _)

private theorem FlatVleftIntegralUltrafilterData.tendstoGtCardSSup {I₁ I₂ : Finset BinaryIndex} (hd : Disjoint I₁ I₂)
    (Φ : FlatVleftIntegralUltrafilterData F (I₁ ∪ I₂) E) {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'}
    (hs : s.IsAdmissible (LocalImpl (I₁ ∪ I₂) E)) (hs' : s'.IsAdmissible (LocalImpl (I₁ ∪ I₂) E))
    (h : s.IsSupportedOn I₁) {x' x'' : PartitionPath BinaryIndex} (hx' : LocalImpl (I₁ ∪ I₂) E x') (h' : x'.IsFiltrationOn I₂)
    (hx'' : LocalImpl (I₁ ∪ I₂) E x'') (h'' : x''.IsFiltrationOn I₂) :
    Tendsto (fun p : ℕ × ℕ =>
      cardSSup (Φ.Φ p) ((s.mapLabels fun x => x.add x').directSum s') (I₁ ∪ I₂) p.2 p.1 -
      cardSSup (Φ.Φ p) ((s.mapLabels fun x => x.add x'').directSum s') (I₁ ∪ I₂) p.2 p.1)
      filterInProof_2 (𝓝 0) := by
  rcases isEmpty_or_nonempty (ρ ⊕ ρ') with hr | hr
  · exact tendsto_const_nhds.congr fun p => by simp [cardSSup]
  have hNeInProof : ∀ j, #(I₁ ∪ I₂) ≤ j →
      (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (cMFieldPropertiesInlLab s' (I₁ ∪ I₂) E j).c u ≠ 0 := by
    intro j hj
    rcases hr with ⟨r | r⟩
    · obtain ⟨i, hi⟩ := hs.2 r
      exact .inl ⟨r, i, by simp [hi]⟩
    · obtain ⟨i, hi⟩ := hs'.2 r
      exact .inr ⟨(r, i, (UniformDyadicSample.nonempty_of_isPushforward hj).some), by simp [cMFieldPropertiesInlLab, hi]⟩
  have key : ∀ {a a' b b' m X e e' : ℝ}, a = a' → b = b' → |a' - m| ≤ e → |b' - m| ≤ e' →
      ‖(Fintype.card (ρ ⊕ ρ') : ℝ) * (a - X) - Fintype.card (ρ ⊕ ρ') * (b - X)‖ ≤
        Fintype.card (ρ ⊕ ρ') * (e + e') := by
    rintro a _ b _ m X e e' rfl rfl h1 h2
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, Nat.abs_cast, sub_sub_sub_cancel_right]
    gcongr
    exact (abs_sub_le a m b).trans (add_le_add h1 (abs_sub_comm m b ▸ h2))
  obtain ⟨K₁, K₁', h₁⟩ := existsMatrixDep_2 (ρ := ρ) hd hs.1 hx' h h'
  obtain ⟨K₂, K₂', h₂⟩ := existsMatrixDep_2 (ρ := ρ) hd hs.1 hx'' h h''
  have hc := ((tendstoGtLam_7 K₁ K₁').add (tendstoGtLam_7 K₂ K₂')).const_mul
    (Fintype.card (ρ ⊕ ρ') : ℝ)
  rw [add_zero, mul_zero] at hc
  refine squeeze_zero_norm' ?_ hc
  filter_upwards [valuePos_37 (#(I₁ ∪ I₂) + 1)] with p ⟨hL, hj⟩
  have hj' : #(I₁ ∪ I₂) ≤ p.2 := by omega
  exact key (sSupEqInl _ (s.mapLabels fun x => x.add x') s' hj' (hNeInProof _ hj'))
    (sSupEqInl _ (s.mapLabels fun x => x.add x'') s' hj' (hNeInProof _ hj'))
    (h₁ p.2 p.1 _ s.β hj (Nat.cast_pos.2 hL) (Φ.vleftIdentity_8 p))
    (h₂ p.2 p.1 _ s.β hj (Nat.cast_pos.2 hL) (Φ.vleftIdentity_8 p))

end context

theorem FlatVleftIntegralUltrafilterData.hsHx (Φ : FlatVleftIntegralUltrafilterData F I E) : IsAdmissibleLocalCondition_8 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' I₁ I₂ x' hs hs' h hx' h' hd h1 h2
  obtain ⟨K, rfl, hK, hK'⟩ : ∃ K, K ∪ I₂ = I ∧ Disjoint K I₂ ∧ I₁ ⊆ K :=
    ⟨I \ I₂, sdiff_union_of_subset h2, sdiff_disjoint, subset_sdiff.2 ⟨h1, hd⟩⟩
  have e : s.mapLabels (fun x => x.add PartitionPath.zero) = s := by
    cases s
    simp [FilteredColumnSystem.mapLabels, aevalIffEqX_2]
  have hvImpl : (s.mapLabels fun x => x.add x').IsAdmissible (LocalImpl (K ∪ I₂) E) :=
    ⟨fun i => localInProof (hs.1 i) hx', hs.2⟩
  have t := Φ.tendstoGtCardSSup hK hs hs' (fun i => ElimCondition.monoFinite (h i) hK') hx' h'
    (localAevalIff hx'.2.2.1) (ElimCondition.monoFinite ElimCondition.aevalIff_6 (empty_subset _))
  rw [e] at t
  exact sub_eq_zero.1 (tendsto_nhds_unique ((Φ.tendstoGtUltrafilter (isAdmissibleInProof_3 hvImpl hs')).sub
    (Φ.tendstoGtUltrafilter (isAdmissibleInProof_3 hs hs'))) (t.mono_left (Ultrafilter.of_le _)))

end ArithmeticProofFramework.FlatRealization
