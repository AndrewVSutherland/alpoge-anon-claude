import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech

noncomputable section

namespace Arithmetic.MilnorWood.PlaneCurves.StepProofs.SubmoduleFieldSubmoduleOfCarrier.FiniteDefMapQTheory

variable {K L : Type} [Field K] [CommRing L] [Algebra K L]

private def toFunMapAdd_19 (W : Submodule K L) (A : Subalgebra K L) (hProjectiveVarietiesBound : ∀ f ∈ A, ∀ q ∈ W, f * q ∈ W)
    (f : A) : W →ₗ[K] W where
  toFun q := ⟨f * q, hProjectiveVarietiesBound f f.2 q q.2⟩
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp [mul_smul_comm]

theorem wLeZ (W Z : Submodule K L) (A : Subalgebra K L) (B : Set L) (hB : B.Finite)
    (hBMemW : B ⊆ W) (hW : W ≤ Z ⊔ Submodule.span K B) (hZW : Z ≤ W)
    (hProjectiveVarietiesBound : ∀ f ∈ A, ∀ q ∈ W, f * q ∈ W) (hAZ : ∀ f ∈ A, ∀ q ∈ Z, f * q ∈ Z)
    (carrierInProof_18 : ∀ f ∈ A, f ≠ 0 → ∀ q ∈ W, ∃ q' ∈ W, f * q' - q ∈ Z) (hA : ¬ Module.Finite K A) :
    W ≤ Z := by
  set Z' : Submodule K W := Z.comap W.subtype
  set BsImpl : Set W := {x | (x : L) ∈ B}
  have hBs : BsImpl.Finite := hB.preimage (Subtype.val_injective.injOn)
  have hspanImpl : Submodule.span K (Z'.mkQ '' BsImpl) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x⟩ -
    obtain ⟨z, hz, y, hy, hxy⟩ := Submodule.mem_sup.mp (hW x.2)
    have hyx : y = (x : L) - z := by rw [← hxy]; ring
    have hyWImpl : y ∈ W := hyx ▸ W.sub_mem x.2 (hZW hz)
    have himgImpl : W.subtype '' BsImpl = B := by
      ext b
      exact ⟨fun ⟨c, hc, hcb⟩ => hcb ▸ hc, fun hb => ⟨⟨b, hBMemW hb⟩, hb, rfl⟩⟩
    have hy' : y ∈ (Submodule.span K BsImpl).map W.subtype := by
      rw [← Submodule.span_image, himgImpl]; exact hy
    obtain ⟨y', hHy_13, hHy_8⟩ := hy'
    have hx : Z'.mkQ x = Z'.mkQ y' := by
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      show ((x - y' : W) : L) ∈ Z
      have : ((x - y' : W) : L) = z := by
        simp only [Submodule.coe_sub]; rw [show (y' : L) = y from hHy_8, hyx]; ring
      rw [this]; exact hz
    change Z'.mkQ x ∈ _
    rw [hx, ← Submodule.map_span]
    exact Submodule.mem_map_of_mem hHy_13
  have : Module.Finite K (W ⧸ Z') := by
    rw [Module.finite_def, ← hspanImpl]
    exact Submodule.fg_span (hBs.image _)
  let Ψ : A →ₗ[K] Module.End K (W ⧸ Z') :=
    { toFun := fun f => Z'.mapQ Z' (toFunMapAdd_19 W A hProjectiveVarietiesBound f) (fun q hq => hAZ f f.2 q hq)
      map_add' := fun f g => by
        ext q
        simp [toFunMapAdd_19, add_mul]
        rfl
      map_smul' := fun c f => by
        ext q
        simp [toFunMapAdd_19]
        rfl }
  have hkerImpl : LinearMap.ker Ψ ≠ ⊥ := by
    intro h
    exact hA (Module.Finite.of_injective Ψ (LinearMap.ker_eq_bot.mp h))
  obtain ⟨f, hf, rEqZero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerImpl
  intro q hq
  obtain ⟨q', hPolynomialConditionIdentity, hq'⟩ := carrierInProof_18 f f.2 (by simpa using rEqZero) q hq
  have h0 : Ψ f (Z'.mkQ ⟨q', hPolynomialConditionIdentity⟩) = 0 := by rw [LinearMap.mem_ker.mp hf]; rfl
  have hfq : f * q' ∈ Z := by
    have := (Submodule.Quotient.mk_eq_zero Z').mp h0
    simpa [Z', Submodule.mem_comap, toFunMapAdd_19] using this
  simpa using Z.sub_mem hfq hq'

end Arithmetic.MilnorWood.PlaneCurves.StepProofs.SubmoduleFieldSubmoduleOfCarrier.FiniteDefMapQTheory
