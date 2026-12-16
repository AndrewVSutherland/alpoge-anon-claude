module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgebraicIndependentIff
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GConditionCondition
open MvPolynomial Arithmetic.V.EffectiveForm

variable (S : UltrafilterTendstoTendstoCharZero) {K₀ L Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

private theorem algOfSize_94 {τ τ' K F : Type} [CommRing K] [CommRing F] (φ : K →+* F) (e : τ → τ')
    (he : Function.Injective e) {y : τ' → F} {w : τ → K} (hw : ∀ t, φ (w t) = y (e t)) {x : K} {g : ℕ}
    (h : AlgOfSize g w x) : AlgOfSize g y (φ x) := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨rename (Option.map e) H, fun h0 => hH ?_, hb.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective he) (by rw [h0, map_zero])
  · rw [aeval_rename]
    have hc : ((fun o : Option τ' => o.elim (φ x) y) ∘ Option.map e) = fun o : Option τ => φ.toIntAlgHom (o.elim x w) := by
      funext o; cases o <;> simp [hw]
    rw [hc, ← comp_aeval_apply, hz, map_zero]

theorem elimAlgOfSize {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : BallEtaleSizedIteratesData G) {g : ℕ} {θ : S.k} (hS : S.GenCardCondition g θ)
    (Z : S.G.Point K₀) (finiteIndexInProof_14 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1)))
    (hZImpl : S.AlgebraicIndependentAlgOfSize_2 g Z finiteIndexInProof_14 ζ T₀) (δ : S.G.Point L) (o : Fin (S.r + 1)) (b : Fin (S.r + 1) → L)
    (T : Finset (Fin (S.r + 1))) (hδ : S.AlgebraicIndependentAlgOfSize_2 g δ o b T) (i₀ : K₀ →ₐ[S.E] Ω) (i₁ : L →ₐ[S.E] Ω)
    (pointSubmodule : Fin (S.r + 1) → Ω) (hxh : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).SrcCompatAevalIffTgtData pointSubmodule) (hxo : pointSubmodule finiteIndexInProof_14 = 1)
    (hyi : AlgebraicIndependent ℚ (Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s))) :
    let y := Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s)
    (∀ l, AlgOfSize (G^[4] g) y (i₀ (ζ l))) ∧ (∀ l, AlgOfSize (G^[4] g) y (i₁ (b l))) ∧
      (∀ l, AlgOfSize (G^[4] g) y (pointSubmodule l)) ∧
      ∀ p : MvPolynomial T₀ ℤ, Bounded g p → aeval (fun s : T₀ => i₀ (ζ s)) p ≠ 0 →
        AlgOfSize (G^[4] g) y (aeval (fun s : T₀ => i₀ (ζ s)) p)⁻¹ := by
  intro y
  have hR : SizeCalculus.AlgOfSizeQuotOfSizeCondition G := hT.1.2.1
  have hζ : ∀ l, AlgOfSize g y (i₀ (ζ l)) := fun l =>
    algOfSize_94 i₀.toRingHom Sum.inl Sum.inl_injective (fun _ => rfl) (hZImpl.2.2.2 l)
  have hb : ∀ l, AlgOfSize g y (i₁ (b l)) := fun l =>
    algOfSize_94 i₁.toRingHom Sum.inr Sum.inr_injective (fun _ => rfl) (hδ.2.2.2 l)
  have h4 : g ≤ G^[4] g := hG.bLePow 4 g
  refine ⟨fun l => (hζ l).mono h4, fun l => (hb l).mono h4, fun l => ?_, fun p hp hp0 => ?_⟩
  · obtain ⟨-, z, -, hPz, hzs⟩ := UltrafilterTendstoTendstoCharZero.existsAevalConditionAlgOfSize_2 S hR hG hS hyi
      (S.G.pointGtHIdentityGt S.homogeneous (i₀.restrictScalars S.k) hZImpl.2.1)
      (S.G.pointGtHIdentityGt S.homogeneous (i₁.restrictScalars S.k) hδ.2.1) hζ hb
    obtain ⟨u, -, hu⟩ := hPz.existsAlgebraMapRange hxh
    have hxl : ∀ m, pointSubmodule m = u * z m := fun m => by simpa using congrFun hu m
    have hz0Impl : z finiteIndexInProof_14 ≠ 0 := fun h => by simpa [h] using (hxl finiteIndexInProof_14).symm.trans hxo
    have hu' : u = (z finiteIndexInProof_14)⁻¹ := eq_inv_of_mul_eq_one_left ((hxl finiteIndexInProof_14).symm.trans hxo)
    have h1 : 1 ≤ G^[3] g := (Nat.le_add_left 1 g).trans (by have := hG.addLeMax 3 g; omega)
    have hd := UltrafilterTendstoTendstoCharZero.algOfSizeAeval_2 hR hyi z hzs (a := X l) (b := X finiteIndexInProof_14) ((boundedDegreeMvPolynomial l).mono h1)
      ((boundedDegreeMvPolynomial finiteIndexInProof_14).mono h1) (by simpa using hz0Impl)
    rw [hxl, hu', inv_mul_eq_div]
    have e : G^[4] g = G (G^[3] g) := Function.iterate_succ_apply' G 3 g
    rw [e]
    simpa using hd
  · have hG2Impl : 2 ≤ G g := by have := hG.addBound_4 g; omega
    have hy : ∀ i, AlgOfSize (G g) y (y i) := fun i =>
      ⟨X none - X (some i), sub_ne_zero.2 fun h => by simpa using X_injective h,
        ((boundedDegreeMvPolynomial _).intermediateFieldGt (boundedDegreeMvPolynomial _)).mono hG2Impl, by simp⟩
    have hDerivativeIdentity_2 : g ≤ G g := (hG.valuationStrictBound_2 g).le
    have hNeInProof : aeval y (rename Sum.inl p) ≠ 0 := by
      rw [aeval_rename]; exact hp0
    have hd := UltrafilterTendstoTendstoCharZero.algOfSizeAeval_2 hR hyi y hy (a := 1) (b := rename Sum.inl p) (boundedDegreeMvPolynomial_2 _)
      ((hp.rename _).mono hDerivativeIdentity_2) hNeInProof
    rw [aeval_rename, map_one, one_div] at hd
    exact hd.mono (hG.powLeSize (i := 2) (j := 4) (by norm_num) le_rfl)

end Corollaries.LogCotangent.GConditionCondition
