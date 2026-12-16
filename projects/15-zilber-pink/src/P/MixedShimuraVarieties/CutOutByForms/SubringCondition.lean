import P.MixedShimuraVarieties.CutOutByForms.MatrixSubmoduleCompletionCondition
import P.MixedShimuraVarieties.MixedSiegelBounds.DistLeAddSpec

set_option autoImplicit false
namespace MixedShimuraBounds.R2Impl
open PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData Filter
variable {n : ℕ} {D : Datum n} {μ₀ : MatrixMvPolynomialCondition n ℂ} {Γ : Subgroup (memPts n)}

theorem atTopMatrix (x : MatrixMvPolynomialCondition n ℚ) : ∀ᶠ s in atTop, matrixInProof_38 s x := eventually_all.2 fun _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)
theorem atTopInProof_33 (D : Datum n) : ∀ᶠ s in atTop, MatrixDerivationCondition D s := by
  obtain ⟨T, e⟩ := IsNoetherian.noetherian D.u
  exact (eventually_ge_atTop n).and ((eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and ((atTopMatrix _).and ((T.eventually_all.2 fun x _ => atTopMatrix x).mono fun s h =>
      e.ge.trans (Submodule.span_mono fun x m => ⟨e.le (Submodule.subset_span m), h x m⟩))))
theorem atTopCardCarrier (h : MixedShimura.DimCondition D μ₀ Γ) : ∀ᶠ s in atTop, Index D μ₀ Γ s :=
  let ⟨_, f, t⟩ := h.2
  (eventually_ge_atTop _).mono fun _ l => ⟨h.1, f.toFinset, l, fun γ m => (t γ m).imp fun _ i => ⟨f.mem_toFinset.2 i.1, i.2⟩⟩
theorem cutOutInWeight_6 {δ δ' : ℕ} {V} (h : CutOutInWeight D μ₀ Γ δ V) (l : δ ≤ δ') : CutOutInWeight D μ₀ Γ δ' V := h.imp fun _ h => ⟨fun _ m =>
  let ⟨k, a, s, f, b, c⟩ := h.1 m
  ⟨k, a.trans l, s, f, fun χ i => ⟨fun j => ((b χ i).1 j).imp l.trans' l.trans', (b χ i).2⟩, c⟩, h.2⟩
theorem subringCondition_11 : SubringCondition_26 := fun _ em grImpl lm pa mp mulBoundInProof ixImpl supportEqUpdate S al n D μ₀ Γ h₀ ar => by
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := em n D μ₀ h₀
  obtain ⟨M₀, m0, z⟩ := OptimalSubvarieties.PrimesPminLogPminData.depGt (grImpl n D μ₀ h₀ g r B 𝔲 e) (lm g)
  have m := Nat.mul_pos three_pos m0
  obtain ⟨⟨Λ, gp⟩, h⟩ := z (3 * M₀) m (dvd_mul_left _ _)
  replace h := h (dvd_mul_right _ _) r B _ _ _ ((S.C B.D).base _ m (dvd_mul_right _ _)).1
  obtain ⟨c, c1, d⟩ := supportEqUpdate n D μ₀ h₀ g r B 𝔲 e _ _ _ Λ h gp
  obtain ⟨c', c2, f⟩ := al g r _ B h
  obtain ⟨s1, s2, s3Impl⟩ := mp n D μ₀ h₀ g r B 𝔲 e _ _ _ Λ h gp
  obtain ⟨𝒯, finsuppAntidiagIffDegree⟩ := h.mod
  obtain ⟨d1, d2⟩ := s3Impl (fun x => c x + x) fun δ => ⟨fun V v => ((d δ).1 V v).imp fun _ i => ⟨fun P j =>
    ⟨(i.1 P j).1.imp fun _ k => ⟨k.1.trans le_self_add, k.2⟩, (i.1 P j).2⟩, i.2⟩, fun Z v => cutOutInWeight_6 ((d δ).2 Z v) le_self_add⟩
  have c3Impl : Monotone fun x => c x + x := c1.add monotone_id
  obtain ⟨R, r1, r2, addBound, zMod_4⟩ := ((eventually_ge_atTop 65536).and ((atTopInProof_33 D).and ((atTopCardCarrier gp.1).and (atTopCardCarrier ar)))).exists
  exact ⟨_, ixImpl n D μ₀ h₀ Λ Γ R _ r1 r2 addBound zMod_4 (fun x z l => c3Impl ((ack_mono_right 6).iterate 1 (Nat.add_le_add_right (c2 (c3Impl l)) _)))
    (mulBoundInProof n D μ₀ h₀ Λ _ gp.1 (pa n D μ₀ h₀ Λ _ _ _ _ 𝒯 _ _ (_ + 65536) _ c' gp.1 finsuppAntidiagIffDegree s1 s2 le_add_self le_self_add c3Impl
      (fun _ => le_add_self) d1 d2 f))⟩
end MixedShimuraBounds.R2Impl
