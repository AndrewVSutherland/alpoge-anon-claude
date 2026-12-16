module
public import P.SerreUniformityBounds.MultiplicityEstimates.CorollariesCondition
public import P.SerreUniformityBounds.MultiplicityEstimates.NeZeroOut

@[expose] public section

namespace Corollaries.EllipticTranscendence.ToAffinePointTheory

open AbcStatement Matrix WeierstrassCurve

namespace CorollariesCondition_226

variable {n : ℕ} [NeZero n]

theorem addMemLattice_2 (Λ : PeriodPair) (m k : ℤ) : m • Λ.ω₁ + k • Λ.ω₂ ∈ Λ.lattice :=
  Submodule.mem_span_pair.2 ⟨m, k, rfl⟩

theorem elimCexpMemLattice_6 (Λ : PeriodPair) (c : Fin 2 → ℤ) :
    (c 0 * Λ.ω₁ + c 1 * Λ.ω₂) / n - elimCexp Λ (fun i => (c i : ZMod n)) ∈ Λ.lattice := by
  have hvImpl : ∀ i, (((c i : ZMod n).val : ℕ) : ℂ) = c i - n * ((c i / n : ℤ) : ℂ) := by
    intro i
    have hz : (((c i : ZMod n).val : ℕ) : ℤ) = c i - n * (c i / n) := by
      rw [ZMod.val_intCast, Int.emod_def]
    have := congrArg (Int.cast : ℤ → ℂ) hz
    push_cast at this
    exact this
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have key : (c 0 * Λ.ω₁ + c 1 * Λ.ω₂) / n - elimCexp Λ (fun i => (c i : ZMod n)) =
      (c 0 / n : ℤ) • Λ.ω₁ + (c 1 / n : ℤ) • Λ.ω₂ := by
    simp only [elimCexp, hvImpl, zsmul_eq_mul]
    field_simp
    ring
  rw [key]
  exact addMemLattice_2 Λ _ _

theorem elimCexpMemLattice (Λ : PeriodPair) (a b : Fin 2 → ZMod n) :
    elimCexp Λ a + elimCexp Λ b - elimCexp Λ (a + b) ∈ Λ.lattice := by
  have h := elimCexpMemLattice_6 (n := n) Λ (fun i => ((a i).val : ℤ) + (b i).val)
  have hc : (fun i => ((((a i).val : ℤ) + (b i).val : ℤ) : ZMod n)) = a + b := by
    funext i
    simp
  simp only [hc] at h
  convert h using 2
  simp only [elimCexp]
  push_cast
  ring

theorem elimCexpMemLattice_8 (Λ : PeriodPair) (a : Fin 2 → ZMod n) :
    n • elimCexp Λ a ∈ Λ.lattice := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have key : n • elimCexp Λ a = ((a 0).val : ℤ) • Λ.ω₁ + ((a 1).val : ℤ) • Λ.ω₂ := by
    simp only [elimCexp, nsmul_eq_mul, zsmul_eq_mul]
    push_cast
    field_simp
  rw [key]
  exact addMemLattice_2 Λ _ _

theorem zModEqElimCexp_3 {G : Type*} [AddCommGroup G] (Λ : PeriodPair) (φ : ℂ →+ G)
    (hkerImpl : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice) (n : ℕ) [NeZero n] :
    ∃ ψ : (Fin 2 → ZMod n) →+ G, ∀ a, ψ a = φ (elimCexp Λ a) :=
  ⟨AddMonoidHom.mk' (fun a => φ (elimCexp Λ a)) fun a b => by
    have h := (hkerImpl _).2 (elimCexpMemLattice Λ a b)
    rw [map_sub, map_add, sub_eq_zero] at h
    exact h.symm, fun _ => rfl⟩

noncomputable def toAffinePoint_29 (W : WeierstrassCurve AlgebraicImpl) :
    W.toAffine.Point →+ (W.map (algebraMap AlgebraicImpl ℂ)).toAffine.Point :=
  WeierstrassCurve.Affine.Point.map (W' := W) (S := AlgebraicImpl) (Algebra.ofId AlgebraicImpl ℂ)

theorem injectiveInProof_253 (W : WeierstrassCurve AlgebraicImpl) : Function.Injective (toAffinePoint_29 W) :=
  WeierstrassCurve.Affine.Point.map_injective _

theorem pMemRange (hMulNonneg_2 : WeierstrassCurveAlgebraicCondition_2) {W : WeierstrassCurve AlgebraicImpl} (hΔ : W.Δ ≠ 0)
    {q : ℕ} (hq : q.Prime) (P : (W.map (algebraMap AlgebraicImpl ℂ)).toAffine.Point) (hP : q • P = 0) :
    P ∈ (toAffinePoint_29 W).range := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, map_zero _⟩
  · obtain ⟨⟨x', rfl⟩, y', rfl⟩ := hMulNonneg_2 W q x y h hΔ hq hP
    exact ⟨.some x' y' ((WeierstrassCurve.Affine.baseChange_nonsingular (W := W) (Algebra.ofId AlgebraicImpl ℂ).injective x' y').mp h), rfl⟩

theorem exists_liftImpl {G : Type*} [AddCommGroup G] {W : WeierstrassCurve AlgebraicImpl}
    (ψ : G →+ (W.map (algebraMap AlgebraicImpl ℂ)).toAffine.Point) (hψ : ∀ g, ψ g ∈ (toAffinePoint_29 W).range) :
    ∃ e : G →+ W.toAffine.Point, ∀ g, toAffinePoint_29 W (e g) = ψ g := by
  let E := AddMonoidHom.ofInjective (injectiveInProof_253 W)
  refine ⟨E.symm.toAddMonoidHom.comp (ψ.codRestrict _ hψ), fun g => ?_⟩
  have := congrArg Subtype.val (E.apply_symm_apply ⟨ψ g, hψ g⟩)
  simp only [E, AddMonoidHom.ofInjective_apply] at this
  exact this

noncomputable def toAffinePoint_42 {W : WeierstrassCurve AlgebraicImpl} : W.toAffine.Point → AlgebraicImpl
  | .zero => 0
  | .some x _ _ => x + W.b₂ / 12

noncomputable def toAffinePoint_47 {W : WeierstrassCurve AlgebraicImpl} : W.toAffine.Point → AlgebraicImpl
  | .zero => 0
  | .some x y _ => 2 * y + W.a₁ * x + W.a₃


theorem weierstrassPIdentity_27 {W : WeierstrassCurve AlgebraicImpl} {Λ : PeriodPair}
    {φ : ℂ →+ (W.map (algebraMap AlgebraicImpl ℂ)).toAffine.Point} (hkerImpl : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice)
    (hvalImpl : ∀ z ∉ Λ.lattice, ∃ h, φ z = .some (Λ.weierstrassP z - (W.map (algebraMap AlgebraicImpl ℂ)).b₂ / 12)
      ((Λ.derivWeierstrassP z - (W.map (algebraMap AlgebraicImpl ℂ)).a₁ *
        (Λ.weierstrassP z - (W.map (algebraMap AlgebraicImpl ℂ)).b₂ / 12) -
          (W.map (algebraMap AlgebraicImpl ℂ)).a₃) / 2) h)
    {P : W.toAffine.Point} {z : ℂ} (hPz : toAffinePoint_29 W P = φ z) :
    (toAffinePoint_42 P : ℂ) = Λ.weierstrassP z ∧ (toAffinePoint_47 P : ℂ) = Λ.derivWeierstrassP z := by
  by_cases hz : z ∈ Λ.lattice
  · have hP : P = 0 := injectiveInProof_253 W (by rw [hPz, map_zero, (hkerImpl z).2 hz])
    subst hP
    exact ⟨(Λ.weierstrassP_coe ⟨z, hz⟩).symm, (Λ.derivWeierstrassP_coe ⟨z, hz⟩).symm⟩
  · obtain ⟨h, hφ⟩ := hvalImpl z hz
    rcases P with _ | ⟨x, y, hxy⟩
    · exact absurd ((hkerImpl z).1 (hPz.symm.trans (map_zero _))) hz
    · rw [hφ] at hPz
      change WeierstrassCurve.Affine.Point.some (algebraMap AlgebraicImpl ℂ x) (algebraMap AlgebraicImpl ℂ y) _ = _
        at hPz
      obtain ⟨hx, hy⟩ := WeierstrassCurve.Affine.Point.some.inj hPz
      rw [map_b₂] at hx hy
      rw [map_a₁, map_a₃] at hy
      change algebraMap AlgebraicImpl ℂ (x + W.b₂ / 12) = _ ∧
        algebraMap AlgebraicImpl ℂ (2 * y + W.a₁ * x + W.a₃) = _
      simp only [map_add, map_mul, map_div₀, map_ofNat]
      constructor
      · linear_combination hx
      · linear_combination 2 * hy + algebraMap AlgebraicImpl ℂ W.a₁ * hx

theorem weierstrassCurveMapZeroEq {W : WeierstrassCurve AlgebraicImpl} {σ : AlgebraicImpl ≃ₐ[ℚ] AlgebraicImpl}
    (hW : W.map (σ : AlgebraicImpl →+* AlgebraicImpl) = W) {P Q : W.toAffine.Point} (hPQ : CorollariesCondition_187 σ P Q) :
    σ (toAffinePoint_42 P) = toAffinePoint_42 Q ∧ σ (toAffinePoint_47 P) = toAffinePoint_47 Q := by
  have hb : σ W.b₂ = W.b₂ := by simpa using congrArg WeierstrassCurve.b₂ hW
  have h1 : σ W.a₁ = W.a₁ := by simpa using congrArg WeierstrassCurve.a₁ hW
  have h3 : σ W.a₃ = W.a₃ := by simpa using congrArg WeierstrassCurve.a₃ hW
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨x, y, h, h', rfl, rfl⟩
  · exact ⟨map_zero σ, map_zero σ⟩
  · simp only [toAffinePoint_42, toAffinePoint_47, map_add, map_mul, map_div₀, map_ofNat, hb, h1, h3]
    exact ⟨trivial, trivial⟩

end CorollariesCondition_226

open CorollariesCondition_226 in
theorem neZeroOut_2 : CorollariesCondition_226 := by
  intro argumentInProof_88 hMulNonneg_2 hAdd W Λ p _ hΔ hp hL
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨φ, hsurj, hkerImpl, hvalImpl⟩ := argumentInProof_88 _ Λ hL
  have hrange : ∀ (q : ℕ) [NeZero q], q.Prime → ∀ a : Fin 2 → ZMod q,
      φ (elimCexp Λ a) ∈ (toAffinePoint_29 W).range := fun q _ hq a =>
    pMemRange hMulNonneg_2 hΔ hq _ (by rw [← map_nsmul, (hkerImpl _).2 (elimCexpMemLattice_8 Λ a)])
  obtain ⟨ψ, hψ⟩ := zModEqElimCexp_3 Λ φ hkerImpl p
  obtain ⟨χ, hχ⟩ := zModEqElimCexp_3 Λ φ hkerImpl 2
  obtain ⟨e, he⟩ := exists_liftImpl ψ fun a => hψ a ▸ hrange p Fact.out a
  obtain ⟨T, hT⟩ := exists_liftImpl χ fun h => hχ h ▸ hrange 2 Nat.prime_two h
  have hsum : ∀ h a, toAffinePoint_29 W (T h + e a) = φ (elimCexp_2 Λ h a) := by
    intro h a
    rw [map_add, hT, he, hχ, hψ, elimCexp_2, map_add]
  refine ⟨e, fun h a => toAffinePoint_42 (T h + e a), fun h a => toAffinePoint_47 (T h + e a), ?_, ?_,
    fun h a => weierstrassPIdentity_27 hkerImpl hvalImpl (hsum h a), ?_⟩
  · intro a b hab
    have hab' := congrArg (toAffinePoint_29 W) hab
    rw [he, he, hψ, hψ] at hab'
    exact neZeroOut p Λ a b ((hkerImpl _).1 (by rw [map_sub, hab', sub_self]))
  · intro P hP
    obtain ⟨z, hz⟩ := hsurj (toAffinePoint_29 W P)
    have hpz : p • z ∈ Λ.lattice := by
      rw [← hkerImpl, map_nsmul, hz, ← map_nsmul, hP, map_zero]
    obtain ⟨m, k, hmkImpl⟩ := Submodule.mem_span_pair.1 hpz
    have hn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
    have hzeq : z = (m * Λ.ω₁ + k * Λ.ω₂) / p := by
      rw [zsmul_eq_mul, zsmul_eq_mul, nsmul_eq_mul] at hmkImpl
      rw [eq_div_iff hn]
      linear_combination -hmkImpl
    have hsub := elimCexpMemLattice_6 (n := p) Λ ![m, k]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsub
    rw [← hzeq] at hsub
    refine ⟨fun i => ((![m, k] i : ℤ) : ZMod p), injectiveInProof_253 W ?_⟩
    rw [he, hψ, ← hz]
    have h0 := (hkerImpl _).2 hsub
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  · intro σ g hW hfix hsend h a
    have h2 : 2 • T h = 0 := injectiveInProof_253 W (by
      rw [map_nsmul, hT, hχ, ← map_nsmul, (hkerImpl _).2 (elimCexpMemLattice_8 Λ h), map_zero])
    have hSubmoduleMatrixEqSmul_3 : CorollariesCondition_187 σ (T h) (T h) := by
      rcases intermediateFieldInProof_131 : T h with _ | ⟨u, v, huv⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · rw [intermediateFieldInProof_131] at h2
        obtain ⟨hu, hvImpl⟩ := hfix u v huv h2
        exact Or.inr ⟨u, v, huv, by rw [hu, hvImpl]; exact huv, rfl, by simp only [hu, hvImpl]⟩
    exact weierstrassCurveMapZeroEq hW (hAdd W σ hW _ _ _ _ hSubmoduleMatrixEqSmul_3 (hsend a))

end Corollaries.EllipticTranscendence.ToAffinePointTheory
