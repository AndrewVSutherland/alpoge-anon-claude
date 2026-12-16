import P.ResidueGeometry.ModuleRealizations.LamSubmoduleCondition

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace LamCondition_12

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def matrixInProof_544 {A : Type} [DecidableEq A] (a b : A) : Matrix Bool A ℤ :=
  Matrix.of fun β k => if k = (bif β then b else a) then 1 else 0

omit [Fact p.Prime] [NeZero p] in
theorem matrixEqSubmoduleZMod {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} (Z : A → MixedSampleSpace → ZMod (p ^ n))
    (a b : A) :
    (fun β ω => ∑ k, ((matrixInProof_544 a b β k : ℤ) : ZMod (p ^ n)) * Z k ω) =
        submoduleZMod_20 (Z a) (Z b) 0 := by
  funext β ω
  cases β <;> simp [matrixInProof_544, submoduleZMod_20]

omit [NeZero p] in
theorem wIdentity_37 {A : Type} [Fintype A] [DecidableEq A] {a b : A} (hab : a ≠ b)
    (y : WittVectorSubfieldCarrier p)
    (w : Matrix Unit A (WittVectorSubfieldCarrier p)) (ha : w () a = 1) (hb : w () b = y)
    (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) :
    matrixFinrank y * (matrixInProof_544 a b).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) = w := by
  ext u k
  obtain rfl : u = () := rfl
  by_cases hka : k = a
  · subst hka
    simp [Matrix.mul_apply, matrixFinrank, matrixInProof_544, hab, ha]
  · by_cases hkbImpl : k = b
    · subst hkbImpl
      simp [Matrix.mul_apply, matrixFinrank, matrixInProof_544, hka, hb]
    · simp [Matrix.mul_apply, matrixFinrank, matrixInProof_544, hka, hkbImpl, h0 k hka hkbImpl]

omit [NeZero p] in
theorem matrixFinrank_2 (y : WittVectorSubfieldCarrier p) : OrthonormalCondition (matrixFinrank y) := by
  refine linearIndependent_unique_iff.2 fun h0 => ?_
  simpa [matrixFinrank] using congrFun h0 false

omit [Fact p.Prime] in
theorem submoduleZModGt_16 {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} {Z : A → MixedSampleSpace → ZMod (p ^ n)}
    (hZImpl : IsUniformLocal fun ω α => Z α ω) {a b : A} (hab : a ≠ b) : IsUniformLocal fun ω β =>
             submoduleZMod_20 (Z a) (Z b) 0 β ω := by
  have h := hZImpl.comp (ResidueGeometry.cardEqFintypeCardCardSubtype (AddMonoidHom.pi fun β : Bool =>
    Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) (bif β then b else a)) fun c =>
      ⟨fun k => if k = b then c true else if k = a then c false else 0, by
        funext β
        cases β <;> simp [hab]⟩)
  convert h using 1
  funext ω β
  cases β <;> simp [submoduleZMod_20]

def zMod_45 (o m : ℕ) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) : ZMod (p ^ (m + 1)) :=
  ((x.val + p ^ (o + 1) * v.val : ℕ) : ZMod (p ^ (m + 1)))

omit [Fact p.Prime] in
theorem powStrictBound_33 {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    x.val + p ^ (o + 1) * v.val < p ^ (m + 1) := by
  have hx := ZMod.val_lt x
  have hvImpl : v.val + 1 ≤ p ^ (m - o) := ZMod.val_lt v
  calc x.val + p ^ (o + 1) * v.val < p ^ (o + 1) * (v.val + 1) := by rw [mul_add, mul_one]; omega
    _ ≤ p ^ (o + 1) * p ^ (m - o) := Nat.mul_le_mul_left _ hvImpl
    _ = p ^ (m + 1) := by rw [← pow_add]; congr 1; omega

omit [Fact p.Prime] in
theorem zModEqPow_7 {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    (zMod_45 o m x v).val = x.val + p ^ (o + 1) * v.val := by
  rw [zMod_45, ZMod.val_natCast, Nat.mod_eq_of_lt (powStrictBound_33 h x v)]

theorem bijectiveGtZMod_6 {o m : ℕ} (h : o ≤ m) :
    Function.Bijective fun nodeInProof : ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o)) =>
        zMod_45 o m nodeInProof.1 nodeInProof.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b e => ?_, ?_⟩
  · have e' := congrArg ZMod.val e
    simp only [zModEqPow_7 h] at e'
    have pos : 0 < p ^ (o + 1) := pow_pos (Fact.out : p.Prime).pos _
    have h1 : a.1.val = b.1.val := by
      have := congrArg (· % p ^ (o + 1)) e'
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using this
    have h2 : a.2.val = b.2.val := by
      rw [h1] at e'
      exact Nat.eq_of_mul_eq_mul_left pos (by omega)
    exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)
  · rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, ← pow_add]
    congr 1
    omega

omit [NeZero p] in
theorem polynomialIdentityEqX_2 {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    ResidueGeometry.lowDigits p (o + 1) (zMod_45 o m x v) = x := by
  rw [ResidueGeometry.lowDigits, zModEqPow_7 h, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero,
    ZMod.natCast_zmod_val]

def submoduleZMod_97 (p o m : ℕ) : MixedSampleSpace → ZMod (p ^ (m + 1)) := fun ω =>
  zMod_45 o m (ResidueGeometry.coordVar (p ^ (o + 1)) 0 ω)
    (ZMod.castHom (pow_dvd_pow p (by omega : m - o ≤ m + 1)) (ZMod (p ^ (m - o)))
        (ResidueGeometry.coordVar (p ^ (m + 1)) 2 ω))

omit [Fact p.Prime] [NeZero p] in
theorem dependsOnSubmoduleZMod_3 (o m : ℕ) :
    DependsOn (submoduleZMod_97 p o m) (({ResidueGeometry.coordIndex (p ^ (o + 1)) 0, ResidueGeometry.coordIndex (p ^ (m + 1)) 2} :
        Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
  fun x y e => by
    simp only [submoduleZMod_97, ResidueGeometry.coordVar]
    rw [e _ (by simp), e _ (by simp)]

theorem dependsOnCoord_2 (q l : ℕ) :
    DependsOn (ResidueGeometry.coordVar q l) (({ResidueGeometry.coordIndex q l} : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
  fun x y e => by
    simp only [ResidueGeometry.coordVar]
    rw [e _ (by simp)]

theorem disjointInProof_4 {q q' l l' : ℕ} (h : l ≠ l') :
    Disjoint ({ResidueGeometry.coordIndex q l} : Finset MixedAlphabetIndex) {ResidueGeometry.coordIndex q' l'} :=
  Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)

theorem submoduleZModGt_13 {o m : ℕ} (h : o ≤ m) :
    IsUniformLocal fun ω b => submoduleZMod_20 (submoduleZMod_97 p o m) (ResidueGeometry.coordVar (p ^ (m + 1)) 1) 0 b ω := by
  have two : ∀ k, 2 ≤ p ^ (k + 1) := fun k =>
    (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero k) p)
  have submoduleInProof_54 : ∀ k l : ℕ, IsUniformLocal (ResidueGeometry.coordVar (p ^ (k + 1)) l) := fun k l =>
    (ResidueGeometry.iffCardSubmoduleIndep.1 (ResidueGeometry.coordGt (two k) (σ := Unit)
        ⟨fun _ => l, fun _ _ _ => rfl⟩)).1 ()
  have hAddSubgroupBound : IsUniformLocal (ResidueGeometry.pairVariables (ResidueGeometry.coordVar (p ^ (o + 1)) 0)
      (ResidueGeometry.coordVar (p ^ (m + 1)) 2)) :=
    ResidueGeometry.indepIff.2 ⟨submoduleInProof_54 o 0, submoduleInProof_54 m 2,
      ResidueGeometry.indepInProof (dependsOnCoord_2 _ _) (dependsOnCoord_2 _ _)
          (disjointInProof_4 (by decide))⟩
  have hallImpl : IsUniformLocal (ResidueGeometry.pairVariables (ResidueGeometry.pairVariables (ResidueGeometry.coordVar (p ^ (o + 1)) 0)
      (ResidueGeometry.coordVar (p ^ (m + 1)) 2))
      (ResidueGeometry.coordVar (p ^ (m + 1)) 1)) :=
    ResidueGeometry.indepIff.2 ⟨hAddSubgroupBound, submoduleInProof_54 m 1, ResidueGeometry.indepInProof
      (ResidueGeometry.ExportDependsOnTheory.dependsOnInProof (dependsOnCoord_2 _ _) (dependsOnCoord_2 _ _))
          (dependsOnCoord_2 _ _)
      (Finset.disjoint_union_left.2 ⟨disjointInProof_4 (by decide), disjointInProof_4 (by decide)⟩)⟩
  have hd : p ^ (m - o) ∣ p ^ (m + 1) := pow_dvd_pow p (by omega)
  let φ : (ZMod (p ^ (o + 1)) × ZMod (p ^ (m + 1))) × ZMod (p ^ (m + 1)) →+
      (ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o))) × ZMod (p ^ (m + 1)) :=
    ((AddMonoidHom.id _).prodMap (ZMod.castHom hd (ZMod (p ^ (m - o)))).toAddMonoidHom).prodMap
        (AddMonoidHom.id _)
  have hφ : Function.Surjective φ := by
    rintro ⟨⟨x, v⟩, w⟩
    obtain ⟨u, rfl⟩ := ZMod.castHom_surjective hd v
    exact ⟨((x, u), w), rfl⟩
  let e : (ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o))) × ZMod (p ^ (m + 1)) ≃
      (Bool → ZMod (p ^ (m + 1))) :=
    ((Equiv.ofBijective _ (bijectiveGtZMod_6 h)).prodCongr (Equiv.refl _)).trans
        (Equiv.boolArrowEquivProd _).symm
  have hu := (hallImpl.comp (ResidueGeometry.cardEqFintypeCardCardSubtype φ hφ)).comp (ResidueGeometry.uniqueApplySymmApply e)
  convert hu using 1
  funext ω b
  cases b <;> simp [submoduleZMod_20, submoduleZMod_97, φ, e]

end LamCondition_12

open LamCondition_12 in
theorem lamCondition_3 : LamCondition_12 := by
  intro hS p _ _ W _ D S U lam m hU hI ok o ho ξ finiteIndexInProof hξ hAevalIffEval A _ _ Z w hZImpl _ coreInProof_95
  obtain ⟨a, b, c, t, hab, ha, hb, h0⟩ := coreInProof_95
  set y := (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t
  have hm : o + 1 ≤ m + 1 := ho
  have hom : o ≤ m := Nat.lt_succ_iff.mp ho
  have hInrIdentity := wIdentity_37 hab y w ha hb h0
  have hV : IsUniformLocal fun ω β => submoduleZMod_20 (Z a) (Z b) 0 β ω := submoduleZModGt_16 hZImpl hab
  have hInrEqElim : IsUniformLocal fun ω α => ResidueGeometry.lowDigits p (o + 1) (Z α ω) :=
      polynomialIdentityGt hZImpl (k := fun _ => o + 1) fun _ => hm
  have hVr : IsUniformLocal fun ω β => ResidueGeometry.lowDigits p (o + 1) (submoduleZMod_20 (Z a) (Z b) 0 β ω) :=
    polynomialIdentityGt hV (k := fun _ => o + 1) fun _ => hm
  have e1 : ξ Z w (Pi.single ((), ⟨o, ho⟩) 1) =
      ξ (submoduleZMod_20 (Z a) (Z b) 0) (matrixFinrank y) (Pi.single ((), ⟨o, ho⟩) 1) := by
    have e := hξ.2.pull Z (matrixInProof_544 a b) (matrixFinrank y) (Pi.single ((), ⟨o, ho⟩) 1) hZImpl
      (by convert hV using 1; funext ω β; exact congrFun (congrFun (matrixEqSubmoduleZMod Z a b) β) ω)
          (matrixFinrank_2 y)
    rw [matrixEqSubmoduleZMod, hInrIdentity] at e
    exact e.symm
  have e2 : finiteIndexInProof (fun α ω => ResidueGeometry.lowDigits p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
      finiteIndexInProof (fun β ω => ResidueGeometry.lowDigits p (o + 1) (submoduleZMod_20 (Z a) (Z b) 0 β ω)) (matrixFinrank y)
        (Pi.single ((), Fin.last o) 1) := by
    have hr : submoduleZMod_20 (fun ω => ResidueGeometry.lowDigits p (o + 1) (Z a ω))
        (fun ω => ResidueGeometry.lowDigits p (o + 1) (Z b ω)) 0 =
        fun β ω => ResidueGeometry.lowDigits p (o + 1) (submoduleZMod_20 (Z a) (Z b) 0 β ω) := by
      funext β ω
      cases β <;> simp [submoduleZMod_20]
    have e := hAevalIffEval.2.pull (fun α ω => ResidueGeometry.lowDigits p (o + 1) (Z α ω)) (matrixInProof_544 a b) (matrixFinrank y)
      (Pi.single ((), Fin.last o) 1) hInrEqElim
      (by
        convert hVr using 1
        funext ω β
        exact (congrFun (congrFun (matrixEqSubmoduleZMod (fun α ω => ResidueGeometry.lowDigits p (o + 1) (Z α ω)) a b) β)
            ω).trans
          (congrFun (congrFun hr β) ω))
      (matrixFinrank_2 y)
    rw [matrixEqSubmoduleZMod, hInrIdentity, hr] at e
    exact e.symm
  rw [e1, e2]
  let ι : ℕ ↪ ℕ := Function.Embedding.refl ℕ
  have pairIdentity : isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o) = ResidueGeometry.coordVar (p ^ (o + 1)) 0 := ResidueGeometry.finsuppEqCoord ι 0
  have f1 : isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m) = ResidueGeometry.coordVar (p ^ (m + 1)) 1 := ResidueGeometry.finsuppEqCoord ι 1
  have H2 : IsUniformLocal fun ω β => submoduleZMod_20 (submoduleZMod_97 p o m) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 β ω := by
    rw [f1]
    exact submoduleZModGt_13 hom
  obtain ⟨g, hg⟩ := ResidueGeometry.conj' H2.1 hV.1 (ResidueGeometry.ExportDependsOnTheory.bothInProof H2 hV)
  have back : ∀ β ω, submoduleZMod_20 (submoduleZMod_97 p o m) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 β (g.1.symm ω) =
      submoduleZMod_20 (Z a) (Z b) 0 β ω :=
    fun β ω => congrFun (congrFun hg ω) β
  have H1 : (fun ω => ResidueGeometry.lowDigits p (o + 1) (submoduleZMod_97 p o m ω)) = isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o) := by
    funext ω
    rw [pairIdentity]
    exact polynomialIdentityEqX_2 hom _ _
  have hElimBindIdentity : ∃ I : Finset MixedAlphabetIndex, elimBind p m ι 1 ∉ I ∧ DependsOn (submoduleZMod_97 p o m) (I : Set MixedAlphabetIndex) :=
    by
    refine ⟨_, fun hmem => ?_, dependsOnSubmoduleZMod_3 o m⟩
    rcases Finset.mem_insert.1 hmem with e | e
    · have e' : (1 : ℕ) = 0 := congrArg Prod.snd e
      omega
    · have e' : (1 : ℕ) = 2 := congrArg Prod.snd (Finset.mem_singleton.1 e)
      omega
  have hPolynomialIdentityIdentity_12 : IsUniformLocal fun ω β => ResidueGeometry.lowDigits p (o + 1)
      (submoduleZMod_20 (submoduleZMod_97 p o m) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 β ω) :=
    polynomialIdentityGt H2 (k := fun _ => o + 1) fun _ => hm
  have q1Impl := hξ.2.zMod_5 (submoduleZMod_20 (submoduleZMod_97 p o m) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0) (matrixFinrank y)
      (Pi.single ((), ⟨o, ho⟩) 1) g H2
    (matrixFinrank_2 y)
  have q2Impl := hAevalIffEval.2.zMod_5 (fun β ω => ResidueGeometry.lowDigits p (o + 1)
      (submoduleZMod_20 (submoduleZMod_97 p o m) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 β ω))
    (matrixFinrank y) (Pi.single ((), Fin.last o) 1) g hPolynomialIdentityIdentity_12 (matrixFinrank_2 y)
  have v1 : (fun β => moveVar g (submoduleZMod_20 (submoduleZMod_97 p o m) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 β)) =
      submoduleZMod_20 (Z a) (Z b) 0 := by
    funext β ω
    exact back β ω
  have v2 : (fun β => moveVar g fun ω => ResidueGeometry.lowDigits p (o + 1)
      (submoduleZMod_20 (submoduleZMod_97 p o m) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 β ω)) =
      fun β ω => ResidueGeometry.lowDigits p (o + 1) (submoduleZMod_20 (Z a) (Z b) 0 β ω) := by
    funext β ω
    exact congrArg (ResidueGeometry.lowDigits p (o + 1)) (back β ω)
  rw [v1] at q1Impl
  rw [v2] at q2Impl
  refine (q2Impl.symm.trans ?_).trans q1Impl
  exact congrArg (g • ·) (hS p W D S U lam m hU hI ok o ho ξ finiteIndexInProof ι
      (submoduleZMod_97 p o m) c t hξ hAevalIffEval H1 hElimBindIdentity H2)

end Arithmetic.AllDegreesForm.ModFibreTransportBotData
