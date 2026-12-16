module
public import P.ThetaIntegralModels.ThetaFunctionCharts.DerivEqVolume
public import P.ThetaIntegralModels.ThetaFunctionCharts.ProdCexpEqCexp
import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData Arithmetic.CharZeroOpensCondition

open scoped ContDiff

private def arithmeticAbelianHeights_266 (i : arithmeticAbelianHeights_35 g) (r : ℂ) (x : arithmeticAbelianHeights_35 g → ℂ) : arithmeticAbelianHeights_35 g → ℂ :=
  fun k => (if k = i then r else 1) * x k

private theorem contDiffInProof_16 (i : arithmeticAbelianHeights_35 g) (r : ℂ) : ContDiff ℂ ∞ (arithmeticAbelianHeights_266 i r) := by
  refine contDiff_pi.2 fun k => ?_
  unfold arithmeticAbelianHeights_266
  fun_prop

private theorem mapsToOpens {i : arithmeticAbelianHeights_35 g} (hi : ∀ p, i ≠ .inl (some p)) (r : ℂ) :
    Set.MapsTo (arithmeticAbelianHeights_266 i r) (opensInProof_3 g) (opensInProof_3 g) := by
  intro x hx
  have h : matrixInProof_68 (fun s => arithmeticAbelianHeights_266 i r x (.inl s)) = matrixInProof_68 fun s => x (.inl s) := by
    simp only [matrixInProof_68, arithmeticAbelianHeights_266]
    congr 1
    funext p
    rw [ite_eq_right_of_eq_false _ _ (eq_false (hi p).symm), one_mul]
  show SiegelImpl (matrixInProof_68 _)
  rw [h]
  exact hx

private def subalgebraOpens_44 (i : arithmeticAbelianHeights_35 g) (hi : ∀ p, i ≠ .inl (some p)) (r : ℂ) :
    subalgebraOpens_11 g →ₐ[ℂ] subalgebraOpens_11 g :=
  subalgebraInProof_12.preimageImpl (arithmeticAbelianHeights_266 i r) (contDiffInProof_16 i r).contDiffOn (mapsToOpens hi r)

private theorem xIdentity_192 (i : arithmeticAbelianHeights_35 g) {r : ℂ} (hr : r ≠ 0) (x : arithmeticAbelianHeights_35 g → ℂ) :
    arithmeticAbelianHeights_266 i r (arithmeticAbelianHeights_266 i r⁻¹ x) = x := by
  funext k
  simp only [arithmeticAbelianHeights_266]
  split_ifs
  · exact mul_inv_cancel_left₀ hr (x k)
  · rw [one_mul, one_mul]

private theorem injectiveSubalgebraOpens_3 {i : arithmeticAbelianHeights_35 g} (hi : ∀ p, i ≠ .inl (some p)) {r : ℂ} (hr : r ≠ 0) :
    Function.Injective (subalgebraOpens_44 i hi r) := by
  intro f f' h
  refine Subtype.ext (funext fun x => ?_)
  have h1 : f.1 ⟨arithmeticAbelianHeights_266 i r (arithmeticAbelianHeights_266 i r⁻¹ x), mapsToOpens hi r (mapsToOpens hi r⁻¹ x.2)⟩ =
      f'.1 ⟨arithmeticAbelianHeights_266 i r (arithmeticAbelianHeights_266 i r⁻¹ x), mapsToOpens hi r (mapsToOpens hi r⁻¹ x.2)⟩ :=
    congrArg (fun f : subalgebraOpens_11 g => f.1 ⟨arithmeticAbelianHeights_266 i r⁻¹ x, mapsToOpens hi r⁻¹ x.2⟩) h
  have hx : (⟨arithmeticAbelianHeights_266 i r (arithmeticAbelianHeights_266 i r⁻¹ x), mapsToOpens hi r (mapsToOpens hi r⁻¹ x.2)⟩ :
      opensInProof_3 g) = x := Subtype.ext (xIdentity_192 i hr x)
  rwa [hx] at h1

private def toOverFunctionField (φ : subalgebraOpens_11 g →+* subalgebraOpens_11 g) (hφ : Function.Injective φ) :
    SubalgebraOpensCarrier g →+* SubalgebraOpensCarrier g :=
  IsFractionRing.lift (g := (algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g)).comp φ)
    ((IsFractionRing.injective _ _).comp hφ)

private theorem commRingCatIdentity_2 (φ : subalgebraOpens_11 g →+* subalgebraOpens_11 g) (hφ : Function.Injective φ)
    (f : subalgebraOpens_11 g) : toOverFunctionField φ hφ (algebraMap _ _ f) = algebraMap _ _ (φ f) :=
  IsFractionRing.lift_algebraMap _ _

private theorem algebraMapIdentity_323 (F : subalgebraOpens g) :
    subalgebraOpens_7 g F = algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) (subalgebraOpens_12 g F) := rfl

private theorem algebraMapIdentity_116 (F : subalgebraOpens g) :
    fractionRingSubalgebraOpens g (algebraMap _ _ F) = subalgebraOpens_7 g F :=
  IsFractionRing.lift_algebraMap _ _

private theorem isFractionRingRingHomExtEq (φ : subalgebraOpens_11 g →+* subalgebraOpens_11 g) (hφ : Function.Injective φ)
    (h : ∀ F, φ (subalgebraOpens_12 g F) = subalgebraOpens_12 g F) (x : FractionRing (subalgebraOpens g)) :
    toOverFunctionField φ hφ (fractionRingSubalgebraOpens g x) = fractionRingSubalgebraOpens g x := by
  have : (toOverFunctionField φ hφ).comp (fractionRingSubalgebraOpens g) = fractionRingSubalgebraOpens g :=
    IsFractionRing.ringHom_ext (A := subalgebraOpens g) fun F => by
      rw [RingHom.comp_apply, algebraMapIdentity_116, algebraMapIdentity_323, commRingCatIdentity_2, h]
  exact congrArg (fun ψ : FractionRing (subalgebraOpens g) →+* SubalgebraOpensCarrier g => ψ x) this

private theorem keyLeibnizEq {K : Type} [Field K] [Algebra ℂ K] (D : Derivation ℂ K K) (σ : K →+* K)
    {A B : K} (hB : B ≠ 0) (hA : σ (D A) = D (σ A)) (hB' : σ (D B) = D (σ B)) :
    σ (D (A / B)) = D (σ (A / B)) := by
  have key : ∀ {A B : K}, B ≠ 0 → D (A / B) * B = D A - A / B * D B := by
    intro A B hB
    have h1 : D (A / B * B) = A / B * D B + B * D (A / B) := D.leibniz (A / B) B
    rw [div_mul_cancel₀ _ hB] at h1
    rw [h1]
    ring
  have hPowLeMul_2 : σ B ≠ 0 := (map_ne_zero σ).2 hB
  apply mul_right_cancel₀ hPowLeMul_2
  rw [map_div₀ σ A B, key hPowLeMul_2, ← map_mul σ, key hB, map_sub, map_mul, map_div₀ σ A B, hA, hB']

private theorem isFractionRingDivSurjectiveEq (φ : subalgebraOpens_11 g →+* subalgebraOpens_11 g) (hφ : Function.Injective φ)
    (j : Fin g) (h : ∀ f, φ (derivationSubalgebraOpens j f) = derivationSubalgebraOpens j (φ f)) (x : SubalgebraOpensCarrier g) :
    toOverFunctionField φ hφ (derivationInProof_9 j x) = derivationInProof_9 j (toOverFunctionField φ hφ x) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := subalgebraOpens_11 g) x
  have hD : ∀ f, derivationInProof_9 j (algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) f) =
      algebraMap _ _ (derivationSubalgebraOpens j f) := algebraMapIdentity_59 j
  have hc : ∀ f, toOverFunctionField φ hφ (derivationInProof_9 j (algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) f)) =
      derivationInProof_9 j (toOverFunctionField φ hφ (algebraMap _ _ f)) := by
    intro f
    rw [hD, commRingCatIdentity_2, commRingCatIdentity_2, h, hD]
  exact keyLeibnizEq _ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb) (hc a) (hc b)

private theorem subalgebraOpensIdentity_16 (hi : ∀ p, (.inr none : arithmeticAbelianHeights_35 g) ≠ .inl (some p)) (r : ℂ)
    (F : subalgebraOpens g) : subalgebraOpens_44 (.inr none) hi r (subalgebraOpens_12 g F) = subalgebraOpens_12 g F := by
  refine Subtype.ext (funext fun x => ?_)
  show F.1 ⟨_, _⟩ = F.1 ⟨_, _⟩
  refine congrArg F.1 (Subtype.ext (funext fun s => ?_))
  show arithmeticAbelianHeights_266 (.inr none) r x.1 (.inl s) = x.1 (.inl s)
  simp [arithmeticAbelianHeights_266]

private theorem subalgebraOpensEqAlgebraMap_2 (hi : ∀ p, (.inr none : arithmeticAbelianHeights_35 g) ≠ .inl (some p))
    (r : ℂ) (M : ℕ) (c : CharZeroDerivationRankGermData g M) :
    subalgebraOpens_44 (.inr none) hi r (subalgebraOpens_2 M c) = algebraMap ℂ _ r * subalgebraOpens_2 M c := by
  refine Subtype.ext (funext fun x => ?_)
  show arithmeticAbelianHeights_266 (.inr none) r x.1 (.inr none) *
      prodCexp 0 M (matrixInProof_68 fun s => arithmeticAbelianHeights_266 (.inr none) r x.1 (.inl s))
        ((1 : ℂ) • fun j => arithmeticAbelianHeights_266 (.inr none) r x.1 (.inr (some j))) c =
    r * (x.1 (.inr none) * prodCexp 0 M (matrixInProof_68 fun s => x.1 (.inl s))
        ((1 : ℂ) • fun j => x.1 (.inr (some j))) c)
  simp only [arithmeticAbelianHeights_266]
  simp
  ring

private theorem subalgebraOpensIdentity_8 (hi : ∀ p, (.inl none : arithmeticAbelianHeights_35 g) ≠ .inl (some p))
    (r : ℂ) (M : ℕ) (c : CharZeroDerivationRankGermData g M) :
    subalgebraOpens_44 (.inl none) hi r (subalgebraOpens_2 M c) = subalgebraOpens_2 M c := by
  refine Subtype.ext (funext fun x => ?_)
  show arithmeticAbelianHeights_266 (.inl none) r x.1 (.inr none) *
      prodCexp 0 M (matrixInProof_68 fun s => arithmeticAbelianHeights_266 (.inl none) r x.1 (.inl s))
        ((1 : ℂ) • fun j => arithmeticAbelianHeights_266 (.inl none) r x.1 (.inr (some j))) c =
    x.1 (.inr none) * prodCexp 0 M (matrixInProof_68 fun s => x.1 (.inl s))
        ((1 : ℂ) • fun j => x.1 (.inr (some j))) c
  simp [arithmeticAbelianHeights_266, matrixInProof_68]

private theorem subalgebraOpensEqAlgebraMap_3 (hi : ∀ p, (.inl none : arithmeticAbelianHeights_35 g) ≠ .inl (some p)) (r : ℂ)
    {d : ℕ} {F : subalgebraOpens g} (hF : MatrixOpensCondition d F) :
    subalgebraOpens_44 (.inl none) hi r (subalgebraOpens_12 g F) = algebraMap ℂ _ (r ^ d) * subalgebraOpens_12 g F := by
  obtain ⟨f, hf⟩ := hF
  refine Subtype.ext (funext fun x => ?_)
  show F.1 ⟨fun s => arithmeticAbelianHeights_266 (.inl none) r x.1 (.inl s), _⟩ = r ^ d * F.1 ⟨fun s => x.1 (.inl s), x.2⟩
  rw [hf, hf]
  simp [arithmeticAbelianHeights_266, matrixInProof_68, mul_pow]
  ring

private theorem subalgebraOpensIdentity_9 (hi : ∀ p, (.inl none : arithmeticAbelianHeights_35 g) ≠ .inl (some p))
    (r : ℂ) (j : Fin g) (f : subalgebraOpens_11 g) :
    subalgebraOpens_44 (.inl none) hi r (derivationSubalgebraOpens j f) = derivationSubalgebraOpens j (subalgebraOpens_44 (.inl none) hi r f) := by
  refine Subtype.ext (funext fun x => ?_)
  set v : arithmeticAbelianHeights_35 g → ℂ := Pi.single (.inr (some j)) 1 with hvImpl
  have hlinImpl : ∀ u : ℂ, arithmeticAbelianHeights_266 (.inl none) r (x.1 + u • v) = arithmeticAbelianHeights_266 (.inl none) r x.1 + u • v := by
    intro u
    funext k
    simp only [arithmeticAbelianHeights_266, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvImpl]
    split_ifs with hk
    · subst hk
      simp
    · ring
  have hm := mapsToOpens hi r x.2
  have hd : (subalgebraInProof_12.derivationAdicCompletion (opensInProof_3 g) v (subalgebraOpens_44 (.inl none) hi r f)).1 x =
      (subalgebraInProof_12.derivationAdicCompletion (opensInProof_3 g) v f).1 ⟨arithmeticAbelianHeights_266 (.inl none) r x.1, hm⟩ := by
    refine subalgebraInProof_12.subalgebraEqD _ _
      (F := fun y => subalgebraInProof_12.castSuccEqLast f (arithmeticAbelianHeights_266 (.inl none) r y))
      (fun y => (subalgebraInProof_12.subalgebraIdentity f _).symm) x ?_
    rw [subalgebraInProof_12.fderivIdentity_9]
    simp only [hlinImpl]
    have hl : HasDerivAt (fun u : ℂ => arithmeticAbelianHeights_266 (.inl none) r x.1 + u • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add (arithmeticAbelianHeights_266 (.inl none) r x.1)
    have hF : HasFDerivAt (subalgebraInProof_12.castSuccEqLast f) (fderiv ℂ (subalgebraInProof_12.castSuccEqLast f) (arithmeticAbelianHeights_266 (.inl none) r x.1))
        (arithmeticAbelianHeights_266 (.inl none) r x.1 + (0 : ℂ) • v) := by
      simpa using (subalgebraInProof_12.differentiableAtSubalgebra f hm).hasFDerivAt
    exact hF.comp_hasDerivAt (0 : ℂ) hl
  show (2 * Real.pi * I : ℂ)⁻¹ * (subalgebraInProof_12.derivationAdicCompletion (opensInProof_3 g) v f).1 ⟨_, hm⟩ =
    (2 * Real.pi * I : ℂ)⁻¹ * (subalgebraInProof_12.derivationAdicCompletion (opensInProof_3 g) v (subalgebraOpens_44 (.inl none) hi r f)).1 x
  rw [hd]


private theorem aevalEqAlgebraMap_3 {ι R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {H : MvPolynomial ι R} {m : ℕ} (hH : H.IsHomogeneous m) (c : S) (y : ι → S) :
    MvPolynomial.aeval (fun a => c * y a) H = c ^ m * MvPolynomial.aeval y H := by
  conv_lhs => rw [H.as_sum]
  conv_rhs => rw [H.as_sum]
  simp only [map_sum, Finset.mul_sum, MvPolynomial.aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : (∑ i ∈ d.support, d i) = m := by
    have h := hH (MvPolynomial.mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

theorem InjectiveInjectiveAlgebraMapMinor.inrInl_21 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)] (T : InjectiveInjectiveAlgebraMapMinor g M c B) :
    MvPolynomialAevalCondition_11 B (algebraMapSubalgebraOpens (g := g) M) := by
  classical
  intro G hG m
  have hi : ∀ p, (.inr none : arithmeticAbelianHeights_35 g) ≠ .inl (some p) := fun p h => by cases h
  set y := algebraMapSubalgebraOpens (g := g) M with hy
  set N := G.totalDegree
  have evalEqNatDegree : ∀ t : ℂ, t ≠ 0 → ∑ n ∈ Finset.range (N + 1),
      MvPolynomial.aeval y (MvPolynomial.homogeneousComponent n G) * algebraMap ℂ (SubalgebraOpensCarrier g) t ^ n = 0 := by
    intro t ht
    set σ := toOverFunctionField (subalgebraOpens_44 (.inr none) hi t).toRingHom (injectiveSubalgebraOpens_3 hi ht)
    have hPowLeMul_2 : ∀ b : B, σ (algebraMap B (SubalgebraOpensCarrier g) b) = algebraMap B (SubalgebraOpensCarrier g) b := by
      intro b
      obtain ⟨x, hx⟩ := T.mem_range b
      rw [← hx]
      exact isFractionRingRingHomExtEq _ _ (subalgebraOpensIdentity_16 hi t) x
    let addMonoidEndInProof_9 : SubalgebraOpensCarrier g →ₐ[B] SubalgebraOpensCarrier g := { σ with commutes' := hPowLeMul_2 }
    have powersInProof : ∀ a, addMonoidEndInProof_9 (y a) = algebraMap ℂ (SubalgebraOpensCarrier g) t * y a := by
      intro a
      show σ (algebraMap _ _ (subalgebraOpens_2 M a)) = _
      rw [commRingCatIdentity_2]
      show algebraMap _ _ (subalgebraOpens_44 (.inr none) hi t (subalgebraOpens_2 M a)) = _
      rw [subalgebraOpensEqAlgebraMap_2, map_mul, ← IsScalarTower.algebraMap_apply]
      rfl
    have h1 : addMonoidEndInProof_9 (MvPolynomial.aeval y G) = MvPolynomial.aeval (fun a => algebraMap ℂ (SubalgebraOpensCarrier g) t * y a) G := by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      simp only [powersInProof]
    rw [hG, map_zero] at h1
    have h2 : MvPolynomial.aeval (fun a => algebraMap ℂ (SubalgebraOpensCarrier g) t * y a) G = ∑ n ∈ Finset.range (N + 1),
        MvPolynomial.aeval y (MvPolynomial.homogeneousComponent n G) * algebraMap ℂ (SubalgebraOpensCarrier g) t ^ n := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent G]
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [aevalEqAlgebraMap_3 (MvPolynomial.homogeneousComponent_isHomogeneous n G), mul_comm]
    exact h2.symm.trans h1.symm
  set P : Polynomial (SubalgebraOpensCarrier g) := ∑ n ∈ Finset.range (N + 1),
    Polynomial.monomial n (MvPolynomial.aeval y (MvPolynomial.homogeneousComponent n G)) with hP
  have oneLeExpExp : (algebraMap ℂ (SubalgebraOpensCarrier g)) '' {t | t ≠ 0} ⊆ {x | P.IsRoot x} := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hP, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    exact evalEqNatDegree t ht
  have hinf : ((algebraMap ℂ (SubalgebraOpensCarrier g)) '' {t : ℂ | t ≠ 0}).Infinite :=
    Set.Infinite.image (fun _ _ _ _ h => (algebraMap ℂ (SubalgebraOpensCarrier g)).injective h)
      (Set.finite_singleton (0 : ℂ)).infinite_compl
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (hinf.mono oneLeExpExp)
  by_cases hm : m ≤ N
  · have h := congrArg (fun p : Polynomial (SubalgebraOpensCarrier g) => p.coeff m) hP0
    simpa [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Nat.lt_succ_of_le hm] using h
  · rw [MvPolynomial.homogeneousComponent_eq_zero (φ := G) (n := m) (by omega), map_zero]

private def elimCexp (α : Fin g → ℝ) (β : Fin g → ℂ) (x : arithmeticAbelianHeights_4 g → ℂ) : arithmeticAbelianHeights_35 g → ℂ :=
  Sum.elim x fun o => o.elim (x none * cexpInProof (matrixInProof_68 x) β α)
    fun j => (matrixInProof_68 x *ᵥ fun k => (α k : ℂ)) j + β j

private theorem contDiffElimCexp (α : Fin g → ℝ) (β : Fin g → ℂ) : ContDiff ℂ ∞ (elimCexp α β) := by
  refine contDiff_pi.2 fun k => ?_
  rcases k with s | _ | j
  · exact contDiff_apply ℂ ℂ s
  · have h : (fun x : arithmeticAbelianHeights_4 g → ℂ => elimCexp α β x (.inr none)) = fun x => x none *
        exp (Real.pi * I * ∑ p, x (some p) * (2 * ((α p.1.1 : ℂ) * α p.1.2)) +
          2 * Real.pi * I * ((fun j => (α j : ℂ)) ⬝ᵥ β)) := by
      funext x
      simp only [elimCexp, Sum.elim_inr, Option.elim, cexpInProof, matrixInProof_68, matrixEqSum_9]
    rw [h]
    fun_prop
  · have h : (fun x : arithmeticAbelianHeights_4 g → ℂ => elimCexp α β x (.inr (some j))) = fun x =>
        ∑ k, (∑ p, x (some p) * matrixInProof_67 p j k) * (α k : ℂ) + β j := by
      funext x
      simp [elimCexp, matrixInProof_68, matrixInProof_117, Matrix.mulVec, dotProduct, Matrix.sum_apply]
    rw [h]
    fun_prop

private theorem mapsToElimCexp (α : Fin g → ℝ) (β : Fin g → ℂ) :
    Set.MapsTo (elimCexp α β) (opensInProof g) (opensInProof_3 g) := fun _ hx => hx

private def subalgebraOpens_40 (α : Fin g → ℝ) (β : Fin g → ℂ) : subalgebraOpens_11 g →ₐ[ℂ] subalgebraOpens g :=
  subalgebraInProof_12.preimageImpl (elimCexp α β) (contDiffElimCexp α β).contDiffOn (mapsToElimCexp α β)

private theorem subalgebraOpensEqF_2 (α : Fin g → ℝ) (β : Fin g → ℂ) (F : subalgebraOpens g) :
    subalgebraOpens_40 α β (subalgebraOpens_12 g F) = F := rfl

private theorem cexpEqExp_15 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (A α : Fin g → ℝ)
    (β w : Fin g → ℂ) :
    cexpInProof τ β α * prodCexp_2 0 τ A (fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j + w j) =
      exp (-(2 * Real.pi * I * ((fun j => (α j : ℂ)) ⬝ᵥ w))) * prodCexp_2 0 τ (A + α) (fun j => β j + w j) := by
  have h1 := prodCexpEqCexp hτ A α (fun j => β j + w j)
  have h2 := cexpIdentity_6 τ β w 1 α
  rw [one_smul, mul_one] at h2
  have hargImpl : (fun j => β j + w j) + τ *ᵥ (fun j => (α j : ℂ)) =
      fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j + w j := by
    funext j
    simp only [Pi.add_apply]
    ring
  have hw : (fun j => β j + w j) = β + w := rfl
  rw [h1, hargImpl, hw, h2, mul_comm (cexpInProof τ β α) (cexp _), ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
    neg_add_cancel, Complex.exp_zero, one_mul]

private theorem expEqPow_11 {M : ℕ} (hM : 0 < M) (q : ℤ) :
    ∃ n : ℕ, exp (2 * Real.pi * I * q / (8 * M ^ 2)) = expInProof_7 M ^ n := by
  have hm : (0 : ℤ) < 8 * M ^ 2 := by positivity
  refine ⟨(q % (8 * M ^ 2)).toNat, ?_⟩
  have hq : (q : ℂ) = (((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) + 8 * M ^ 2 * ((q / (8 * M ^ 2) : ℤ) : ℂ) := by
    have h0 : (((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) = ((q % (8 * M ^ 2) : ℤ) : ℂ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg q hm.ne')]
    rw [h0]
    have h := Int.emod_add_mul_ediv q (8 * M ^ 2)
    exact_mod_cast h.symm
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [expInProof_7, ← Complex.exp_nat_mul, hq]
  have he : 2 * Real.pi * I * ((((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) + 8 * M ^ 2 * ((q / (8 * M ^ 2) : ℤ) : ℂ)) /
      (8 * M ^ 2) = (((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) +
        ((q / (8 * M ^ 2) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    field_simp
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem zMODEqAlgebraMap {M : ℕ} (hM : 0 < M) (a' b' : Fin g → ℤ)
    (a : CharZeroDerivationRankGermData g M) : ∃ (c : CharZeroDerivationRankGermData g M) (n : ℕ),
      (∀ j, ((c.1 j : ℕ) : ℤ) ≡ ((a.1 j : ℕ) : ℤ) + a' j [ZMOD M] ∧
        ((c.2 j : ℕ) : ℤ) ≡ ((a.2 j : ℕ) : ℤ) + b' j [ZMOD M]) ∧
      subalgebraOpens_40 (fun j => (a' j : ℝ) / M) (fun j => (b' j : ℂ) / M) (subalgebraOpens_2 M a) =
        algebraMap ℂ (subalgebraOpens g) (expInProof_7 M ^ n) * expInProof_5 M c := by
  obtain ⟨c, k, hc, hθ⟩ := prodCexpEqExp hM (fun j => ((a.1 j : ℕ) : ℤ) + a' j)
    (fun j => ((a.2 j : ℕ) : ℤ) + b' j)
  set S : ℤ := ∑ j, a' j * ((a.2 j : ℕ) : ℤ) with hS
  obtain ⟨n, hn⟩ := expEqPow_11 hM (8 * M * k - 8 * S)
  refine ⟨c, n, hc, Subtype.ext (funext fun x => ?_)⟩
  set α : Fin g → ℝ := fun j => (a' j : ℝ) / M with hα
  set β : Fin g → ℂ := fun j => (b' j : ℂ) / M with hβ
  set τ := matrixInProof_68 x.1 with matrixInProof_982
  have hτ : τ.IsSymm := x.2.1
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  show x.1 none * cexpInProof τ β α *
      prodCexp 0 M τ ((1 : ℂ) • fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j) a =
    expInProof_7 M ^ n * (x.1 none * prodCexp 0 M τ 0 c)
  rw [one_smul]
  show x.1 none * cexpInProof τ β α * prodCexp_2 0 τ (fun j => ((a.1 j : ℕ) : ℝ) / M)
      (fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j + ((a.2 j : ℕ) : ℂ) / M) = _
  rw [mul_assoc, cexpEqExp_15 hτ]
  have hA : (fun j => ((a.1 j : ℕ) : ℝ) / M) + α = fun j => ((((a.1 j : ℕ) : ℤ) + a' j : ℤ) : ℝ) / M := by
    funext j
    simp only [Pi.add_apply, hα]
    push_cast
    ring
  have hB : (fun j => β j + ((a.2 j : ℕ) : ℂ) / M) =
      fun j => (0 : Fin g → ℂ) j + ((((a.2 j : ℕ) : ℤ) + b' j : ℤ) : ℂ) / M := by
    funext j
    simp only [hβ, Pi.zero_apply]
    push_cast
    ring
  have hIcoMembership := hθ 0 τ 0
  beta_reduce at hIcoMembership
  rw [hA, hB, hIcoMembership, prodCexp]
  have hX : (fun j => (α j : ℂ)) ⬝ᵥ (fun j => ((a.2 j : ℕ) : ℂ) / M) = (S : ℂ) / M ^ 2 := by
    simp only [dotProduct, hα, hS]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have hζ : exp (-(2 * Real.pi * I * ((fun j => (α j : ℂ)) ⬝ᵥ (fun j => ((a.2 j : ℕ) : ℂ) / M)))) *
      exp (2 * Real.pi * I / M) ^ k = exp (2 * Real.pi * I * ((8 * M * k - 8 * S : ℤ) : ℂ) / (8 * M ^ 2)) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, hX]
    congr 1
    push_cast
    field_simp
    ring
  rw [← hn, ← hζ]
  ring

private theorem mvPolynomialEqAlgebraMap {ι B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)]
    (hB : ∀ b : B, algebraMap B (SubalgebraOpensCarrier g) b ∈ (fractionRingSubalgebraOpens g).range) (G : MvPolynomial ι B) :
    ∃ q : subalgebraOpens g, q ≠ 0 ∧ ∃ H : MvPolynomial ι (subalgebraOpens g), ∀ w : ι → subalgebraOpens_11 g,
      subalgebraOpens_7 g q * MvPolynomial.aeval (fun a => algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) (w a)) G =
        algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) (MvPolynomial.eval₂ (subalgebraOpens_12 g).toRingHom w H) := by
  classical
  choose x hx using hB
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (subalgebraOpens g)) G.support
    (fun d => x (G.coeff d))
  have hq' : ∀ d ∈ G.support, ∃ r : subalgebraOpens g,
      algebraMap (subalgebraOpens g) (FractionRing (subalgebraOpens g)) r =
        algebraMap (subalgebraOpens g) (FractionRing (subalgebraOpens g)) q * x (G.coeff d) := by
    intro d hd
    obtain ⟨r, hr⟩ := RingHom.mem_rangeS.1 (hq d hd)
    exact ⟨r, hr.trans (Algebra.smul_def _ _)⟩
  choose p hp using hq'
  refine ⟨q, nonZeroDivisors.ne_zero q.2,
    ∑ d ∈ G.support.attach, MvPolynomial.monomial d.1 (p d.1 d.2), fun w => ?_⟩
  have hcoeff : ∀ d (hd : d ∈ G.support), subalgebraOpens_7 g q * algebraMap B (SubalgebraOpensCarrier g) (G.coeff d) =
      algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) (subalgebraOpens_12 g (p d hd)) := by
    intro d hd
    rw [← hx, ← algebraMapIdentity_323, ← algebraMapIdentity_116, ← algebraMapIdentity_116, ← map_mul,
      hp d hd]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.mul_sum, MvPolynomial.eval₂_sum, map_sum, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.eval₂_monomial, ← mul_assoc, hcoeff d.1 d.2, map_mul,
    map_finsuppProd]
  simp only [map_pow]
  rfl

private theorem mvPolynomialEqZero_56 {ι B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)]
    (hinj : Function.Injective (algebraMap B (SubalgebraOpensCarrier g)))
    (hB : ∀ b : B, algebraMap B (SubalgebraOpensCarrier g) b ∈ (fractionRingSubalgebraOpens g).range)
    (ψ : subalgebraOpens_11 g →+* subalgebraOpens g) (hψ : ∀ F, ψ (subalgebraOpens_12 g F) = F) (v : ι → subalgebraOpens_11 g) (y : ι → B)
    (hy : ∀ a, algebraMap B (SubalgebraOpensCarrier g) (y a) = subalgebraOpens_7 g (ψ (v a))) (G : MvPolynomial ι B)
    (hG : MvPolynomial.aeval (fun a => algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) (v a)) G = 0) :
    MvPolynomial.aeval y G = 0 := by
  obtain ⟨q, hq, H, hH⟩ := mvPolynomialEqAlgebraMap hB G
  have h1 : MvPolynomial.eval₂ (subalgebraOpens_12 g).toRingHom v H = 0 := by
    apply IsFractionRing.injective (subalgebraOpens_11 g) (SubalgebraOpensCarrier g)
    rw [← hH, hG, mul_zero, map_zero]
  have hc : ψ.comp (subalgebraOpens_12 g).toRingHom = RingHom.id _ := RingHom.ext hψ
  have h2 : MvPolynomial.eval₂ (RingHom.id _) (fun a => ψ (v a)) H = 0 := by
    have h := MvPolynomial.eval₂_comp_left ψ (subalgebraOpens_12 g).toRingHom v H
    rw [h1, map_zero, hc] at h
    exact h.symm
  have h3 := hH fun a => subalgebraOpens_12 g (ψ (v a))
  have h4 : MvPolynomial.eval₂ (subalgebraOpens_12 g).toRingHom (fun a => subalgebraOpens_12 g (ψ (v a))) H = 0 := by
    have h := MvPolynomial.eval₂_comp_left (subalgebraOpens_12 g).toRingHom (RingHom.id _) (fun a => ψ (v a)) H
    rw [h2, map_zero, RingHom.comp_id] at h
    exact h.symm
  rw [h4, map_zero] at h3
  apply hinj
  show Algebra.ofId B (SubalgebraOpensCarrier g) (MvPolynomial.aeval y G) = algebraMap B (SubalgebraOpensCarrier g) 0
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, map_zero]
  have hy' : (fun a => Algebra.ofId B (SubalgebraOpensCarrier g) (y a)) =
      fun a => algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) (subalgebraOpens_12 g (ψ (v a))) := funext hy
  rw [hy']
  exact (mul_eq_zero.1 h3).resolve_left ((map_ne_zero_iff _ (injectiveSubalgebraOpens (g := g))).2 hq)

private theorem cEqT {M : ℕ} {c t : CharZeroDerivationRankGermData g M}
    (h : ∀ j, ((c.1 j : ℕ) : ℤ) ≡ ((t.1 j : ℕ) : ℤ) [ZMOD M] ∧ ((c.2 j : ℕ) : ℤ) ≡ ((t.2 j : ℕ) : ℤ) [ZMOD M]) :
    c = t := by
  have key : ∀ u v : Fin M, ((u : ℕ) : ℤ) ≡ ((v : ℕ) : ℤ) [ZMOD M] → u = v := fun u v huv =>
    Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.1 huv) u.2 v.2)
  exact Prod.ext (funext fun j => key _ _ (h j).1) (funext fun j => key _ _ (h j).2)

private theorem powEqExp (M : ℕ) (hM : 0 < M) : expInProof_7 M ^ (8 * M ^ 2) = 1 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [expInProof_7, ← Complex.exp_nat_mul]
  push_cast
  rw [show (8 * (M : ℂ) ^ 2) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I by field_simp]
  exact Complex.exp_two_pi_mul_I

theorem InjectiveInjectiveAlgebraMapMinor.subschemeEqLimits {M c : ℕ} {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)] (hM : 0 < M) (T : InjectiveInjectiveAlgebraMapMinor g M c B)
    (a₀ t : CharZeroDerivationRankGermData g M) :
    ∃ (s : Algebra.adjoin B (Set.range (algebraMapSubalgebraOpens (g := g) M)) →ₐ[B] B) (u : Bˣ),
      s ⟨algebraMapSubalgebraOpens M a₀, Algebra.subset_adjoin ⟨a₀, rfl⟩⟩ = u * T.null t := by
  classical
  set a' : Fin g → ℤ := fun j => ((t.1 j : ℕ) : ℤ) - ((a₀.1 j : ℕ) : ℤ) with ha'
  set b' : Fin g → ℤ := fun j => ((t.2 j : ℕ) : ℤ) - ((a₀.2 j : ℕ) : ℤ) with hb'
  choose e n he hψ using fun a => zMODEqAlgebraMap (g := g) hM a' b' a
  set ψ := subalgebraOpens_40 (g := g) (fun j => (a' j : ℝ) / M) (fun j => (b' j : ℂ) / M) with hDerivativeEqPow
  set y' : CharZeroDerivationRankGermData g M → B := fun a => T.root ^ n a * T.null (e a) with hy'
  have hvalImpl : ∀ a, algebraMap B (SubalgebraOpensCarrier g) (y' a) = subalgebraOpens_7 g (ψ.toRingHom (subalgebraOpens_2 M a)) := by
    intro a
    simp only [hy', map_mul, map_pow, T.hAlgebraMapIdentity_3, T.hAlgebraMapEqSubalgebraOpens]
    show _ = subalgebraOpens_7 g (ψ (subalgebraOpens_2 M a))
    rw [hψ a, map_mul, AlgHom.commutes, map_pow]
  set f := MvPolynomial.aeval (R := B) (algebraMapSubalgebraOpens (g := g) M) with hf
  have hkerImpl : ∀ G ∈ RingHom.ker f, MvPolynomial.aeval y' G = 0 := fun G hG =>
    mvPolynomialEqZero_56 T.injective T.mem_range ψ.toRingHom (fun F => rfl) (subalgebraOpens_2 M) y' hvalImpl G
      (RingHom.mem_ker.1 hG)
  have oneLeExpExp : IsUnit T.root := by
    refine IsUnit.of_pow_eq_one (n := 8 * M ^ 2) (T.injective ?_) (by positivity)
    rw [map_pow, T.hAlgebraMapIdentity_3, ← map_pow, powEqExp M hM, map_one, map_one]
  refine ⟨(Ideal.Quotient.liftₐ (RingHom.ker f) (MvPolynomial.aeval y') hkerImpl).comp
    ((Ideal.quotientKerEquivRange f).symm.toAlgHom.comp
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval B _)).toAlgHom),
    (oneLeExpExp.pow (n a₀)).unit, ?_⟩
  have ht : e a₀ = t := by
    refine cEqT fun j => ⟨?_, ?_⟩
    · have h := (he a₀ j).1
      rwa [ha', add_sub_cancel] at h
    · have h := (he a₀ j).2
      rwa [hb', add_sub_cancel] at h
  have hsymm : (Ideal.quotientKerEquivRange f).symm ⟨algebraMapSubalgebraOpens M a₀, ⟨MvPolynomial.X a₀, by simp [hf]⟩⟩ =
      Ideal.Quotient.mk _ (MvPolynomial.X a₀) := by
    rw [AlgEquiv.symm_apply_eq]
    refine Subtype.ext ?_
    simp [Ideal.quotientKerEquivRange, hf]
  simp only [AlgHom.comp_apply]
  have hr : (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval B (algebraMapSubalgebraOpens (g := g) M))).toAlgHom
      ⟨algebraMapSubalgebraOpens M a₀, Algebra.subset_adjoin ⟨a₀, rfl⟩⟩ =
        ⟨algebraMapSubalgebraOpens M a₀, ⟨MvPolynomial.X a₀, by simp⟩⟩ := rfl
  rw [hr]
  erw [hsymm]
  show MvPolynomial.aeval y' (MvPolynomial.X a₀) = _
  rw [MvPolynomial.aeval_X]
  simp [hy', ht]

theorem genEqAlgebraMap (g : ℕ) : ∃ σ : SubalgebraOpensCarrier g →+* SubalgebraOpensCarrier g,
    (∀ (M : ℕ) (a : CharZeroDerivationRankGermData g M), σ (algebraMapSubalgebraOpens M a) = algebraMapSubalgebraOpens M a) ∧
    (∀ (j : Fin g) (f : SubalgebraOpensCarrier g), σ (derivationInProof_9 j f) = derivationInProof_9 j (σ f)) ∧
    ∀ (d : ℕ) (F : subalgebraOpens g), MatrixOpensCondition d F → σ (subalgebraOpens_7 g F) = 2 ^ d * subalgebraOpens_7 g F := by
  have hi : ∀ p, (.inl none : arithmeticAbelianHeights_35 g) ≠ .inl (some p) := fun p h => by cases h
  have hinj := injectiveSubalgebraOpens_3 hi (two_ne_zero (α := ℂ))
  refine ⟨toOverFunctionField (subalgebraOpens_44 (.inl none) hi 2).toRingHom hinj, fun M a => ?_, fun j f => ?_,
    fun d F hF => ?_⟩
  · show toOverFunctionField _ _ (algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) (subalgebraOpens_2 M a)) =
      algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) (subalgebraOpens_2 M a)
    rw [commRingCatIdentity_2]
    exact congrArg _ (subalgebraOpensIdentity_8 hi 2 M a)
  · exact isFractionRingDivSurjectiveEq _ _ j (subalgebraOpensIdentity_9 hi 2 j) f
  · rw [algebraMapIdentity_323, commRingCatIdentity_2]
    show algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) (subalgebraOpens_44 (.inl none) hi 2 (subalgebraOpens_12 g F)) = _
    rw [subalgebraOpensEqAlgebraMap_3 hi 2 hF, map_mul, ← IsScalarTower.algebraMap_apply, map_pow, map_ofNat]

end Arithmetic.AbelianHeights
