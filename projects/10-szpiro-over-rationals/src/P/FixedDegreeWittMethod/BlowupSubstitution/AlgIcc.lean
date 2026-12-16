module
public import P.FixedDegreeWittMethod.BlowupSubstitution.ArithmeticSubmoduleMatrixCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.BlowupSubstitution
open ArithmeticProofFramework MvPolynomial Arithmetic.WittVectorMethod.Core

variable {γ Φ B : Type} {s A : ℕ}

def mvPolynomialIcc_2 (γ B : Type) (s A : ℕ) :
    MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ (Fin s ⊕ icc_4 B s A × Bool)) ℤ :=
  (rename (Sum.map id Sum.inl) :
    MvPolynomial (γ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ (Fin s ⊕ icc_4 B s A × Bool)) ℤ).toRingHom

def mvPolynomialIcc (g : icc_4 B s A) : MvPolynomial (γ ⊕ (Fin s ⊕ icc_4 B s A × Bool)) ℤ :=
  X (.inr (.inr (g, false)))

def mvPolynomialIcc_3 (g : icc_4 B s A) : MvPolynomial (γ ⊕ (Fin s ⊕ icc_4 B s A × Bool)) ℤ :=
  X (.inr (.inr (g, true)))

open Classical in
def mvPolynomialIcc_6 [Fintype B] (E : ℕ) (f : icc_4 B s A) :
    MvPolynomial (γ ⊕ (Fin s ⊕ icc_4 B s A × Bool)) ℤ :=
  ∏ g ∈ Finset.univ.erase f, (mvPolynomialIcc g * mvPolynomialIcc_3 g) ^ E

open Classical in
theorem mvPolynomialEqProd_13 [Fintype B] (E : ℕ) (f : icc_4 B s A) :
    (mvPolynomialIcc f * mvPolynomialIcc_3 f : MvPolynomial (γ ⊕ (Fin s ⊕ icc_4 B s A × Bool)) ℤ) ^ E * mvPolynomialIcc_6 E f =
      ∏ g, (mvPolynomialIcc g * mvPolynomialIcc_3 g) ^ E := by
  unfold mvPolynomialIcc_6
  exact Finset.mul_prod_erase _ (fun g => (mvPolynomialIcc g * mvPolynomialIcc_3 g) ^ E) (Finset.mem_univ f)

def mvPolynomialIcc_4 [Fintype B] (𝓜 : ModelInProof γ s Φ B) (A l E : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ icc_4 B s A × Bool)) ℤ :=
  mvPolynomialIcc_2 γ B s A 𝓜.dl ^ (l + 1) * ∏ g, (mvPolynomialIcc g * mvPolynomialIcc_3 g) ^ E

def mvPolynomialIcc_5 [Fintype B] (𝓜 : ModelInProof γ s Φ B) (A l E : ℕ) (f : icc_4 B s A) (j a b : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ icc_4 B s A × Bool)) ℤ :=
  mvPolynomialIcc_2 γ B s A 𝓜.dl ^ (l + 1 - j) * mvPolynomialIcc_6 E f * mvPolynomialIcc f ^ (E - a) * mvPolynomialIcc_3 f ^ (E - b)

theorem powIdentity_327 [Fintype B] (𝓜 : ModelInProof γ s Φ B) (A l E : ℕ) (f : icc_4 B s A) {j a b : ℕ}
    (hj : j ≤ l + 1) (ha : a ≤ E) (hb : b ≤ E) :
    mvPolynomialIcc_2 γ B s A 𝓜.dl ^ j * mvPolynomialIcc f ^ a * mvPolynomialIcc_3 f ^ b * mvPolynomialIcc_5 𝓜 A l E f j a b =
      mvPolynomialIcc_4 𝓜 A l E := by
  rw [mvPolynomialIcc_4, ← mvPolynomialEqProd_13 E f, mvPolynomialIcc_5, mul_pow,
    ← pow_mul_pow_sub (mvPolynomialIcc_2 γ B s A 𝓜.dl) hj,
    ← pow_mul_pow_sub (mvPolynomialIcc f : MvPolynomial (γ ⊕ (Fin s ⊕ icc_4 B s A × Bool)) ℤ) ha,
    ← pow_mul_pow_sub (mvPolynomialIcc_3 f : MvPolynomial (γ ⊕ (Fin s ⊕ icc_4 B s A × Bool)) ℤ) hb]
  ring

theorem inlIdentity_72 (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ icc_4 B s A × Bool → S)
    (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    polynomialAlgebraicNumbers κ x (mvPolynomialIcc_2 γ B s A P) = polynomialAlgebraicNumbers κ (fun i => x (.inl i)) P := by
  show eval₂ (Int.castRingHom S) (Sum.elim (fun g => (κ g : S)) x) (rename (Sum.map id Sum.inl) P) =
    eval₂ (Int.castRingHom S) (Sum.elim (fun g => (κ g : S)) fun i => x (.inl i)) P
  rw [eval₂_rename]
  congr 1
  funext v
  cases v <;> rfl

theorem inrIdentity_27 (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ icc_4 B s A × Bool → S)
    (g : icc_4 B s A) : polynomialAlgebraicNumbers κ x (mvPolynomialIcc g) = x (.inr (g, false)) :=
  eval₂_X _ _ _

theorem inrIdentity_29 (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ icc_4 B s A × Bool → S)
    (g : icc_4 B s A) : polynomialAlgebraicNumbers κ x (mvPolynomialIcc_3 g) = x (.inr (g, true)) :=
  eval₂_X _ _ _

section
variable {γ ι S : Type} [CommRing S] (κ : γ → ℤ) (x : ι → S) (Θ : S)

theorem mulIdentity_578 (a b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    subInProof_4 κ x Θ (a * b) = subInProof_4 κ x Θ a * subInProof_4 κ x Θ b :=
  Polynomial.eval₂_mul _ _

theorem polynomialIdentity_101 (r : MvPolynomial (γ ⊕ ι) ℤ) : subInProof_4 κ x Θ (Polynomial.C r) = polynomialAlgebraicNumbers κ x r :=
  Polynomial.eval₂_C _ _

theorem polynomialIdentity_100 : subInProof_4 κ x Θ (Polynomial.X : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) = Θ :=
  Polynomial.eval₂_X _ _

theorem powIdentity_351 (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (n : ℕ) :
    subInProof_4 κ x Θ (a ^ n) = subInProof_4 κ x Θ a ^ n :=
  Polynomial.eval₂_pow _ _ _
end

theorem inlIdentity_80 (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ icc_4 B s A × Bool → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    subInProof_4 κ x Θ (a.map (mvPolynomialIcc_2 γ B s A)) = subInProof_4 κ (fun i => x (.inl i)) Θ a := by
  unfold subInProof_4
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun P => inlIdentity_72 κ x P

theorem icc_4.iccLe (f : icc_4 B s A) (i : Fin s) : -(A : ℤ) ≤ f.addSubmonoidIffCoeff i ∧ f.addSubmonoidIffCoeff i ≤ A :=
  (f.2.2 i).2

theorem icc_4.wBound_2 (l c W : ℕ) (f : icc_4 B s A) : f.minNatAbsInProof l c W ≤ W := by
  unfold icc_4.minNatAbsInProof
  split_ifs <;> omega

def algIcc_2 [Fintype B] (𝓜 : ModelInProof γ s Φ B) (A l c W D₀ : ℕ) (singleMembership : icc_4 B s A) :
    algIcc γ Φ B s A where
  D := mvPolynomialIcc_4 𝓜 A l (A + W + D₀ + 1)
  W := 𝓜.W.map (mvPolynomialIcc_2 γ B s A)
  y f := Sum.elim
    (fun a => Polynomial.C (mvPolynomialIcc_5 𝓜 A l (A + W + D₀ + 1) f 1 0 0 * mvPolynomialIcc_3 f) *
      (𝓜.el a).map (mvPolynomialIcc_2 γ B s A))
    (Sum.elim (fun _ => Polynomial.C (mvPolynomialIcc_4 𝓜 A l (A + W + D₀ + 1) * mvPolynomialIcc_3 f)) fun i =>
      Polynomial.C (mvPolynomialIcc_5 𝓜 A l (A + W + D₀ + 1) f 1 (-(f.addSubmonoidIffCoeff i + f.inlEqOne)).toNat 0 *
        mvPolynomialIcc f ^ (f.addSubmonoidIffCoeff i + f.inlEqOne).toNat) * (𝓜.el (𝓜.inv (𝓜.fr f.1 i))).map (mvPolynomialIcc_2 γ B s A))
  be f := Polynomial.C (mvPolynomialIcc_5 𝓜 A l (A + W + D₀ + 1) f l (f.minNatAbsInProof l c W) D₀) *
    (𝓜.el (𝓜.primrecGtUnpair_2 f.1)).map (mvPolynomialIcc_2 γ B s A) ^ l
  polynomialMvPolynomial f o := o.elim 0 fun i => (𝓜.el (𝓜.fr f.1 i)).map (mvPolynomialIcc_2 γ B s A)
  idealMvPolynomial f o := o.elim Polynomial.X fun i => (𝓜.mp (𝓜.fr f.1 i)).map (mvPolynomialIcc_2 γ B s A)
  zzImpl f o := o.elim (Polynomial.C (mvPolynomialIcc_4 𝓜 A l (A + W + D₀ + 1) * mvPolynomialIcc f)) fun i =>
    Polynomial.C (mvPolynomialIcc_5 𝓜 A l (A + W + D₀ + 1) f 1 (f.addSubmonoidIffCoeff i).toNat 0 * mvPolynomialIcc f ^ (-f.addSubmonoidIffCoeff i).toNat) *
      Polynomial.X
  multiplicityLeMul f := !decide (f.2.1 = 0)
  inf := singleMembership
  monic := ⟨𝓜.monic.1.map _, fun f o => by
    cases o with
    | none => exact Polynomial.monic_X
    | some i => exact (𝓜.monic.2 _).map _⟩

theorem singleMembershipAlgIcc : ModelSingleMembershipCondition := by
  intro γ Φ B _ s A l c W D₀ 𝓜 singleMembership
  refine ⟨algIcc_2 𝓜 A l c W D₀ singleMembership, rfl, ?_⟩
  unfold RenameInlCondition
  dsimp only
  refine ⟨fun f => by simp [algIcc_2], rfl, fun f => ⟨rfl, rfl⟩, fun f i => ⟨rfl, rfl⟩,
    fun κ S _ x Θ => ⟨?_, fun f => ⟨fun a => ?_, ?_, fun i => ?_, ?_, ?_, fun i Ξ => ?_⟩⟩⟩
  · simp only [algIcc_2, mvPolynomialIcc_4, map_mul, map_pow, map_prod, inlIdentity_72, inrIdentity_27, inrIdentity_29,
      IsUnit.mul_iff, isUnit_pow_iff (by omega : l + 1 ≠ 0), isUnit_pow_iff (by omega : A + W + D₀ + 1 ≠ 0),
      IsUnit.prod_univ_iff, Prod.forall, Bool.forall_bool]
  · have h := congrArg (polynomialAlgebraicNumbers κ x) (powIdentity_327 𝓜 A l (A + W + D₀ + 1) f (j := 1) (a := 0) (b := 0)
      (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, inlIdentity_72, inrIdentity_27, inrIdentity_29] at h
    simp only [algIcc_2, Sum.elim_inl, mulIdentity_578, polynomialIdentity_101, inlIdentity_80, map_mul, inrIdentity_29]
    linear_combination (x (.inr (f, true)) * subInProof_4 κ (fun i => x (.inl i)) Θ (𝓜.el a)) * h
  · simp only [algIcc_2, Sum.elim_inr, Sum.elim_inl, mulIdentity_578, polynomialIdentity_101, map_mul, inrIdentity_29]
  · have he := f.iccLe i
    have h := congrArg (polynomialAlgebraicNumbers κ x) (powIdentity_327 𝓜 A l (A + W + D₀ + 1) f (j := 1)
      (a := (-(f.addSubmonoidIffCoeff i + f.inlEqOne)).toNat) (b := 0) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, inlIdentity_72, inrIdentity_27, inrIdentity_29] at h
    simp only [algIcc_2, Sum.elim_inr, mulIdentity_578, polynomialIdentity_101, powIdentity_351, inlIdentity_80, map_mul, map_pow, inrIdentity_27]
    linear_combination (x (.inr (f, false)) ^ (f.addSubmonoidIffCoeff i + f.inlEqOne).toNat *
      subInProof_4 κ (fun i => x (.inl i)) Θ (𝓜.el (𝓜.inv (𝓜.fr f.1 i)))) * h
  · have hu := f.wBound_2 l c W
    have h := congrArg (polynomialAlgebraicNumbers κ x) (powIdentity_327 𝓜 A l (A + W + D₀ + 1) f (j := l)
      (a := f.minNatAbsInProof l c W) (b := D₀) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, inlIdentity_72, inrIdentity_27, inrIdentity_29] at h
    simp only [algIcc_2, mulIdentity_578, polynomialIdentity_101, powIdentity_351, inlIdentity_80]
    linear_combination (subInProof_4 κ (fun i => x (.inl i)) Θ (𝓜.el (𝓜.primrecGtUnpair_2 f.1)) ^ l) * h
  · simp only [algIcc_2, Option.elim, mulIdentity_578, polynomialIdentity_101, map_mul, inrIdentity_27]
  · have he := f.iccLe i
    have h := congrArg (polynomialAlgebraicNumbers κ x) (powIdentity_327 𝓜 A l (A + W + D₀ + 1) f (j := 1)
      (a := (f.addSubmonoidIffCoeff i).toNat) (b := 0) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, inlIdentity_72, inrIdentity_27, inrIdentity_29] at h
    simp only [algIcc_2, Option.elim, mulIdentity_578, polynomialIdentity_101, polynomialIdentity_100, powIdentity_351, map_mul, map_pow, inrIdentity_27]
    linear_combination (x (.inr (f, false)) ^ (-f.addSubmonoidIffCoeff i).toNat * Ξ) * h

end Arithmetic.WittVectorMethod.BlowupSubstitution
