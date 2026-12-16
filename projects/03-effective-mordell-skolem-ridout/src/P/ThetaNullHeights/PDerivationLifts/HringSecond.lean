module

public import P.ThetaNullHeights.PDerivationLifts.PrimeCharPCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

variable {p : ℕ} {V K : Type} [CommRing V] [CommRing K] {first : V →+* K} {second : V → K}
  {ε : K}

private theorem equivIdentity_32 (hbij : Function.Bijective fun v => (first v, second v)) (x : K × K) :
    first ((Equiv.ofBijective _ hbij).symm x) = x.1 :=
  congrArg Prod.fst ((Equiv.ofBijective _ hbij).apply_symm_apply x)

private theorem secondIdentity_2 (hbij : Function.Bijective fun v => (first v, second v))
    (x : K × K) : second ((Equiv.ofBijective _ hbij).symm x) = x.2 :=
  congrArg Prod.snd ((Equiv.ofBijective _ hbij).apply_symm_apply x)

private theorem vEqW_10 (hbij : Function.Bijective fun v => (first v, second v))
    {v w : V} (h₁ : first v = first w) (h₂ : second v = second w) : v = w :=
  hbij.1 (Prod.ext h₁ h₂)

private noncomputable def toFunEquiv (hV : MapAddDepMapMulLeftEqAddData p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) {B : Type} [CommRing B]
    (π : B →+* K) (δ : B → K) (hδ : MapAddDepMapMulLeftEqAddData p π ε δ) : B →+* V where
  toFun b := (Equiv.ofBijective _ hbij).symm (π b, δ b)
  map_one' := vEqW_10 hbij (by simp [equivIdentity_32])
    (by rw [secondIdentity_2 hbij, hV.matrixEqS, hδ.matrixEqS])
  map_mul' a b := vEqW_10 hbij (by simp [equivIdentity_32])
    (by simp only [secondIdentity_2, hV.map_mul, hδ.map_mul, equivIdentity_32])
  map_zero' := vEqW_10 hbij (by simp [equivIdentity_32])
    (by rw [secondIdentity_2 hbij, hV.toFunEqZero, hδ.toFunEqZero])
  map_add' a b := vEqW_10 hbij (by simp [equivIdentity_32])
    (by simp only [secondIdentity_2, hV.map_add, hδ.map_add, equivIdentity_32, map_add])

private theorem equivIdentityEq_2 (hV : MapAddDepMapMulLeftEqAddData p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) {B : Type} [CommRing B]
    (π : B →+* K) (δ : B → K) (hδ : MapAddDepMapMulLeftEqAddData p π ε δ) (b : B) :
    first (toFunEquiv hV hbij π δ hδ b) = π b :=
  equivIdentity_32 hbij _

private theorem secondIdentity_3 (hV : MapAddDepMapMulLeftEqAddData p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) {B : Type} [CommRing B]
    (π : B →+* K) (δ : B → K) (hδ : MapAddDepMapMulLeftEqAddData p π ε δ) (b : B) :
    second (toFunEquiv hV hbij π δ hδ b) = δ b :=
  secondIdentity_2 hbij _

private theorem isNilpotentRingHom_2 [Fact p.Prime] (hV : MapAddDepMapMulLeftEqAddData p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) : IsNilpotent (RingHom.ker first) := by
  refine ⟨2, le_bot_iff.1 ?_⟩
  rw [sq, Ideal.mul_le]
  intro v hvImpl w hw
  rw [RingHom.mem_ker] at hvImpl hw
  refine (Submodule.mem_bot _).2 (vEqW_10 hbij ?_ ?_)
  · rw [map_mul, hvImpl, zero_mul, map_zero]
  · rw [hV.map_mul, hvImpl, hw, zero_pow (Fact.out : p.Prime).ne_zero, hV.toFunEqZero]
    ring

theorem hringSecond : ArithmeticAbelianHeightsCondition_260 := by
  intro hring p _ B A K _ _ _ _ _ _ π ε δ hδ
  obtain ⟨V, _, first, second, hV, hbij⟩ := hring p K ε
  let := (toFunEquiv hV hbij _ δ hδ).toAlgebra
  let := (π.comp (algebraMap B A)).toAlgebra
  let f : A →ₐ[B] K := { π with commutes' := fun _ => rfl }
  let g : V →ₐ[B] K := { first with commutes' := equivIdentityEq_2 hV hbij _ δ hδ }
  have hg : Function.Surjective g := fun k =>
    ⟨(Equiv.ofBijective _ hbij).symm (k, 0), equivIdentity_32 hbij _⟩
  let L := Algebra.FormallySmooth.liftOfSurjective f g hg (isNilpotentRingHom_2 hV hbij)
  have hL : first.comp (L : A →+* V) = π :=
    RingHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply f g hg _)
  exact ⟨fun a => second (L a), hL ▸ hV.comp (L : A →+* V), fun b =>
    (congrArg second (L.commutes b)).trans (secondIdentity_3 hV hbij _ δ hδ b)⟩

end Arithmetic.AbelianHeights.PDerivationLifts
