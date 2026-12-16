import P.CurvesOverFunctionFields.NodalModelStabilization.Approx
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SkelParTheory

open Module
open scoped NNReal Classical

theorem valueNonneg_343 {p : Prop} {n : ℤ} (h : p → 0 ≤ n) : 0 ≤ if p then n else 0 := by
  split_ifs with hp
  exacts [h hp, le_rfl]

theorem groundCondition_15 : GroundCondition_28 := by
  intro G K W hSt hBD L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2 hg hNeInProof
  have hC := G.aevalEqAlgebraMap
  have hV := hM.toValuationAlgebraMapInjRedData
  obtain ⟨f1, f2, -, f4⟩ := (K.skel L S).2.2.2.1 β hβ h2
  have tt := (f4 _ (S.topMemRangeBound.mpr f1)).mpr (.inr rfl)
  obtain ⟨s, H, s0, s1, s2, H0, H1, b1Impl, b2Impl, b3Impl, b4Impl⟩ := hBD L Ω F t hB X b S M hM β hβ h2 hNeInProof
  have st := hSt L Ω F t hB X b S M hM β hβ h2.le
  unfold EtaleCoordinates.IndexMatrixCondition
  generalize S.signIdentity β = φ at *
  have elimInProof_5 : ∀ δ ∈ S.rangeBound, M.grpOver s H δ ≠ 0 := fun δ hδ => by
    have : M.v δ.1 ((s δ.1)⁻¹ • H δ) = 1 := by
      rw [hV.mulIdentity_27, (H0 δ hδ).2, map_inv₀, inv_mul_cancel₀ ((map_ne_zero _).mpr (s0 _))]
    exact (hV.redIff this.le).mp this
  have n1 := S.topMemRangeBound.mpr hβ
  have n2Impl := S.topMemRangeBound.mpr f1
  have ne : S.topInProof φ ≠ S.topInProof β := fun h => f2 (S.injectiveTop h)
  obtain ⟨u, u0, u1, primrecGtUnpair, wittVector⟩ : ∃ u : ∀ i, S.K i, (∀ i, i ≠ (S.topInProof β).1 → u i = 0) ∧
      (S.topInProof β).2.valuationIdentity (u (S.topInProof β).1) = -1 ∧ (S.topInProof φ).2.valuationIdentity (u (S.topInProof φ).1) = 1 ∧
      ∀ δ ∉ S.rangeBound, δ.1 = (S.topInProof β).1 → δ.2.valuationIdentity (u δ.1) = 0 := by
    clear b2Impl b3Impl st f4 h2
    generalize S.topInProof β = ψ at *
    generalize S.topInProof φ = χ at *
    obtain ⟨i, Q⟩ := ψ
    obtain ⟨_, P⟩ := χ
    obtain rfl := tt
    obtain ⟨T, t1, t2, t3Impl, -⟩ := hC.ratFunc_48 L _ P Q hg fun h => ne (h ▸ rfl)
    refine ⟨Pi.single _ T, fun j hj => Pi.single_eq_of_ne hj _, by simpa using t2, by simpa using t1, ?_⟩
    rintro ⟨_, R⟩ hR rfl
    simpa using t3Impl R (fun h => hR (h ▸ n2Impl)) fun h => hR (h ▸ n1)
  have unit : ∀ δ ∈ S.rangeBound, δ.1 = (S.topInProof β).1 → u δ.1 * M.grpOver s H δ ≠ 0 ∧ δ.2.valuationIdentity (u δ.1 * M.grpOver s H δ) = 0 := by
    intro δ hδ h
    have nz : ∀ {γ : S.endInProof}, γ.2.valuationIdentity (u γ.1) ≠ 0 → u γ.1 ≠ 0 := fun h e => h (by rw [e, PlaceImpl.valuationEqWithZero])
    rcases (f4 δ hδ).mp h with rfl | rfl <;>
      exact ⟨mul_ne_zero (nz (by omega)) (elimInProof_5 _ hδ), by rw [hC.unfoldVAdd _ _ _ _ _ (nz (by omega)) (elimInProof_5 _ hδ)]; omega⟩
  let c : S.endInProof → L := fun δ => δ.2.val (u δ.1 * M.grpOver s H δ)
  obtain ⟨y₁, hy⟩ := approx hC S S.rangeBound (fun δ => algebraMap L _ (c (S.topInProof δ)) / M.grpOver s H δ)
    fun δ => 1 - δ.2.valuationIdentity (M.grpOver s H δ)
  let y : ∀ i, S.K i := fun i => if i = (S.topInProof β).1 then u i else y₁ i
  have off : ∀ δ ∈ S.rangeBound, δ.1 ≠ (S.topInProof β).1 →
      (δ.2.oneLeFinrank 0 (y δ.1 * M.grpOver s H δ) ∧ δ.2.val (y δ.1 * M.grpOver s H δ) = c (S.topInProof δ)) ∧ c δ = 0 := fun δ hδ h => by
    refine ⟨cIdentity_16 hC _ ?_, (cIdentity_16 hC δ.2 (.inl (by rw [u0 _ h]; simp))).2⟩
    have := δ.2.algebraMapInProof_3 hC.unfoldVAdd (hy δ hδ) (.inr (le_refl (δ.2.valuationIdentity (M.grpOver s H δ))))
    rwa [sub_add_cancel, sub_mul, div_mul_cancel₀ _ (elimInProof_5 δ hδ), ← show y δ.1 = y₁ δ.1 from if_neg h] at this
  have on : ∀ δ : S.endInProof, δ.1 = (S.topInProof β).1 → y δ.1 = u δ.1 := fun δ h => if_pos h
  have ap : S.OrderDualCondition {(S.topInProof β).1} := fun γ hγ h1 h2 => S.other γ (S.rangeBoundIffOnePoint.mp hγ) (h2.trans h1.symm)
  obtain ⟨a, a1, a2, a3⟩ := W.twist L Ω F t hB X b S M hM s H {(S.topInProof β).1} ∅ y s0 H0 ap
    (by
      rintro _ rfl
      rw [hg, show S.rangeBound.filter (·.1 = (S.topInProof β).1) = {S.topInProof φ, S.topInProof β} from ?_, Finset.sum_pair ne, b2Impl, b3Impl]
      · norm_num
      ext γ
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h => ((f4 γ h.1).mp h.2).symm, ?_⟩
      rintro (rfl | rfl)
      exacts [⟨n2Impl, tt⟩, ⟨n1, rfl⟩])
    (fun δ hδ => by
      have hLe_2 := S.topMemRangeBound.mpr hδ
      by_cases h1 : δ.1 = (S.topInProof β).1
      · rw [(off _ hLe_2 (ap δ hδ h1)).1.2, S.hTopIdentity, on δ h1]
        exact ⟨.inr (unit δ hδ h1).2.ge, rfl⟩
      refine ⟨(off δ hδ h1).1.1, (off δ hδ h1).1.2.trans ?_⟩
      by_cases h3 : (S.topInProof δ).1 = (S.topInProof β).1
      · rw [on _ h3]
      · rw [(off _ hLe_2 h3).1.2, S.hTopIdentity, (off _ hLe_2 h3).2, (off δ hδ h1).2])
    fun δ hδ h => have h := h.resolve_right (Finset.notMem_empty δ)
      .inr (on δ h ▸ (wittVector δ hδ h).ge)
  have topIdentity : ∀ δ ∈ S.rangeBound, (S.topInProof δ).1 = (S.topInProof β).1 → M.v δ.1 (s δ.1 • a) = 1 ∧
      δ.2.valuationIdentity (M.red δ.1 (s δ.1 • a)) = -δ.2.valuationIdentity (M.grpOver s H δ) := fun δ hδ h => by
    obtain ⟨⟨h1, h3⟩, -⟩ := off δ hδ fun e => ap δ hδ e h
    obtain ⟨h4, h5⟩ := unit _ (S.topMemRangeBound.mpr hδ) h
    have h6Impl := h3.trans_ne (((S.topInProof δ).2.valuationIdentityIff_2 hC h4 (.inr h5.ge)).mpr h5)
    have h7 : y δ.1 * M.grpOver s H δ ≠ 0 := fun e => h6Impl ((δ.2.iffAlgebraMap hC h1).mpr (.inl e))
    have h8Impl := (δ.2.valuationIdentityIff_2 hC h7 h1).mp h6Impl
    rw [hC.unfoldVAdd _ _ _ _ _ (left_ne_zero_of_mul h7) (elimInProof_5 δ hδ), ← (a1 _).2] at h8Impl
    exact ⟨(hV.redIff (a1 _).1).mpr ((a1 _).2 ▸ left_ne_zero_of_mul h7), by omega⟩
  obtain ⟨p1, p2⟩ := topIdentity β hβ rfl
  obtain ⟨q1Impl, q2Impl⟩ := topIdentity φ f1 tt
  have z : degreeLeFinrank (M.DualNumberInProof (S.topInProof β).1) a = 0 := (st a _ _ p1 q1Impl).trans (by rw [if_pos f2]; omega)
  rw [s1, one_smul] at p1 p2
  have a0 : a ≠ 0 := fun h => by simp [h] at p1
  have reg : ∀ x, M.DualNumberInProof (S.topInProof β).1 x → 0 ≤ x.valuationIdentity a := by
    rintro x ⟨γ, h1, h3⟩
    by_cases hγ : γ ∈ S.rangeBound
    swap
    · exact (a3 γ hγ (.inl h1) x h3).resolve_left a0
    have A : ∀ δ ∈ S.rangeBound, M.Over x δ → x.valuationIdentity (H δ) = 0 → 0 ≤ x.valuationIdentity a := fun δ hδ h4 h5 => by
      have h0 : H δ ≠ 0 := fun e => s0 δ.1 (by simpa [e] using (H0 δ hδ).2.symm)
      have := (a2 δ hδ x h4).resolve_left (mul_ne_zero a0 h0)
      rwa [hC.unfoldVAdd _ _ _ _ _ a0 h0, h5, add_zero] at this
    rcases (f4 γ hγ).mp h1 with rfl | rfl <;> rw [M.overIff] at h3
    exacts [A β hβ h3 ((H1 x).1 h3), A φ f1 h3 ((H1 x).2 h3)]
  have none : ∀ x, M.DualNumberInProof (S.topInProof β).1 x → x.valuationIdentity a = 0 := fun x hx => by
    by_contra h
    rw [valuationIdentityIdentity_28 _ a (hC.ratFunc_4 Ω F a a0).toFinset fun x _ h => by simpa using h,
      Finset.sum_eq_zero_iff_of_nonneg fun x _ => valueNonneg_343 (reg x)] at z
    exact h (by simpa [hx] using z x (by simpa using h))
  refine ⟨a, (s φ.1 • a)⁻¹, (s φ.1)⁻¹, ⟨fun x hx => .inr (reg x hx), p1, by omega⟩, ⟨fun x hx => ?_, ?_, ?_⟩,
    inv_ne_zero (s0 _), by rw [map_inv₀, logInvEq, s2, neg_neg], ?_⟩
  · refine x.inrOrderIdentity hC (smul_ne_zero (s0 _) a0) ?_
    rw [Algebra.smul_def, x.valuationIdentityIdentity_7 hC.unfoldVAdd hC.ratFunc (s0 _), none x (tt ▸ hx)]
  · rw [map_inv₀, q1Impl, inv_one]
  · rw [hV.redIdentity_2 q1Impl, φ.2.orderIdentity hC.unfoldVAdd ((hV.redIff q1Impl.le).mp q1Impl)]
    omega
  · rw [smul_inv₀, mul_smul_comm, mul_inv_cancel₀ a0, Algebra.algebraMap_eq_smul_one]

end Arithmetic.FunctionFieldCurves.SkelParTheory
