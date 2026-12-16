import P.ResidueGeometry.ModuleRealizations.LamSubmoduleCondition

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace LamSubmoduleCondition_9
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem coeffEqRange_2 {i : ℕ} (hi : i ≠ 0) {x y : WittVectorSubfieldCarrier p} (h : (p : WittVectorSubfieldCarrier p) ^ i ∣ x - y) :
    x.coeff 0 = y.coeff 0 := by
  obtain ⟨c, hc⟩ := h
  have e := congrArg WittVector.constantCoeff hc
  rw [map_sub, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow hi, zero_mul,
      sub_eq_zero] at e
  exact e

theorem isUnitZMod_4 {z : ℤ} (hz : ((z : WittVectorSubfieldCarrier p)).coeff 0 ≠ 0) (N : ℕ) :
    IsUnit (z : ZMod (p ^ (N + 1))) := by
  have hz' : (z : PrimeFieldClosure p) ≠ 0 := by
    have e : ((z : WittVectorSubfieldCarrier p)).coeff 0 = (z : PrimeFieldClosure p) :=
        map_intCast (WittVector.constantCoeff (p := p) (R := PrimeFieldClosure p)) z
    rwa [e] at hz
  rw [ResidueGeometry.isUnitIffZMod, ResidueGeometry.digitAt, pow_zero, Nat.div_one, ZMod.natCast_val,
    ZMod.cast_intCast (dvd_pow_self p N.succ_ne_zero)]
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact hz' ((CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p z).2 h0)

theorem zModGt_6 {A : Type} [Fintype A] [DecidableEq A] {Z : A → MixedSampleSpace → ZMod (p ^ n)}
    (hZImpl : IsUniformLocal fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : IsUnit (L a : ZMod (p ^ n))) :
    IsUniformLocal fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (↑ha.unit⁻¹ * y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same,
        ← mul_assoc,
      ha.mul_val_inv, one_mul]⟩
  exact hZImpl.comp (ResidueGeometry.cardEqFintypeCardCardSubtype f hf)

theorem matrixInProof_136 : OrthonormalCondition (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this

theorem matrixSingle_4 {A : Type} [DecidableEq A] {a b : A} (hab : a ≠ b) (r : A → WittVectorSubfieldCarrier p)
    (hr : (r a).coeff 0 ≠ 0) :
    OrthonormalCondition (Matrix.of ![r, Pi.single b 1]) := by
  have e : (fun α l => ((Matrix.of ![r, Pi.single b 1] : Matrix (Fin 2) A (WittVectorSubfieldCarrier p)) α l).coeff 0) =
      ![fun l => (r l).coeff 0, fun l => ((Pi.single b 1 : A → WittVectorSubfieldCarrier p) l).coeff 0] := by
    funext α l
    fin_cases α <;> rfl
  unfold OrthonormalCondition
  rw [e, LinearIndependent.pair_iff]
  intro s t h
  have ha := congrFun h a
  have hs : s = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.single_apply, hab,
        ite_false,
      WittVector.zero_coeff, mul_zero, add_zero] at ha
    exact (mul_eq_zero.1 ha).resolve_right hr
  subst hs
  have hb := congrFun h b
  simpa using hb

section Rule
variable [NeZero p] {W : ResidueGaussianGeometry p} {ζ : BotStepLinesCases W n} {ξ : SubmoduleZModCarrier W n} {κ : ℝ}

theorem matrixEqZMod (F : BaseSubmoduleZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → MixedSampleSpace → ZMod (p ^ n)}
    (hZImpl : IsUniformLocal fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : IsUnit (L a : ZMod (p ^ n)))
    (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : WittVectorSubfieldCarrier p)) d =
        ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d hZImpl (zModGt_6 hZImpl L ha) matrixInProof_136
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (zModGt_6 hZImpl L ha)] at h
  rw [h]
  rfl

theorem matrixIdentity_489 (F : BaseSubmoduleZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → MixedSampleSpace → ZMod (p ^ n)}
    (hZImpl : IsUniformLocal fun ω α => Z α ω) (r s : A → WittVectorSubfieldCarrier p) (hw : OrthonormalCondition (Matrix.of ![r, s])) (j : Fin n) :
    ξ Z (Matrix.of ![r, s]) (Pi.single (0, j) 1) =
        ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  let i : Unit ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => rfl⟩
  have hz : ∀ q : Fin 2 × Fin n, q.1 ∉ Set.range i →
      (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) q = 0 :=
    fun q hq => Pi.single_eq_of_ne (fun e => hq ⟨(), by rw [e]; rfl⟩) _
  rw [F.sub Z _ i _ hZImpl hw hz]
  congr 1
  funext q
  rcases q with ⟨⟨⟩, k⟩
  by_cases e : k = j
  · subst e
    simp only [i, Pi.single_eq_same]
    exact Pi.single_eq_same (M := fun _ : Fin 2 × Fin n => ℝ≥0) ((0 : Fin 2), k) 1
  · simp [e, i]

theorem matrixIdentity_657 (F : BaseSubmoduleZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → MixedSampleSpace → ZMod (p ^ n)}
    (hZImpl : IsUniformLocal fun ω α => Z α ω) {a b : A} (hab : a ≠ b) (r : A → WittVectorSubfieldCarrier p) (hr : (r a).coeff 0 ≠ 0)
    (x : WittVectorSubfieldCarrier p)
    {i : ℕ} (j : Fin n) (hj : (j : ℕ) < i) :
    ξ Z (Matrix.of fun _ : Unit => r + ((p : WittVectorSubfieldCarrier p) ^ i * x) • Pi.single b 1)
        (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  have hr' : ((r + ((p : WittVectorSubfieldCarrier p) ^ i * x) • Pi.single b 1 : A → WittVectorSubfieldCarrier p) a).coeff 0 ≠ 0 := by
    simpa [Pi.single_apply, hab] using hr
  have hlev : ∀ k, subMembership (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (0, j')) (k + i) ≤
      subMembership (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (1, j')) k := by
    intro k
    unfold subMembership
    rw [Finset.sum_eq_zero fun j' _ => ?_]
    · exact bot_le
    · by_cases e : j' = j
      · subst e
        exact ite_eq_right_iff.2 fun h => absurd h (by omega)
      · simp [e]
  have sh := F.mvPolynomialDvdAeval Z (Matrix.of ![r, Pi.single b 1]) _ 0 1 i x (by decide) hZImpl
      (matrixSingle_4 hab r hr) hlev
  have row : (Matrix.of ![r, Pi.single b 1]).updateRow 0
      ((Matrix.of ![r, Pi.single b 1]) 0 + ((p : WittVectorSubfieldCarrier p) ^ i * x) •
          (Matrix.of ![r, Pi.single b 1]) 1) =
      Matrix.of ![r + ((p : WittVectorSubfieldCarrier p) ^ i * x) • Pi.single b 1, Pi.single b 1] := by
    ext α l
    fin_cases α <;> simp
  rw [row] at sh
  rw [← matrixIdentity_489 F hZImpl _ _ (matrixSingle_4 hab r hr), ← sh,
      matrixIdentity_489 F hZImpl _ _ (matrixSingle_4 hab _ hr')]

theorem matrixIdentity_854 (F : BaseSubmoduleZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → MixedSampleSpace → ZMod (p ^ n)}
    (hZImpl : IsUniformLocal fun ω α => Z α ω) (w : A → WittVectorSubfieldCarrier p) (r : A → ℤ) {k₀ : A}
    (hk₀ : (w k₀).coeff 0 ≠ 0) {i : ℕ}
    (hi : i ≠ 0) (hwr : ∀ k, (p : WittVectorSubfieldCarrier p) ^ i ∣ w k - r k) (j : Fin n) (hj : (j : ℕ) < i) :
    ξ Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ β => (r β : WittVectorSubfieldCarrier p)) (Pi.single ((), j) 1) := by
  have hc : IsUnit (w k₀) := WittVector.isUnit_of_coeff_zero_ne_zero _ hk₀
  have hrc : ((r k₀ : WittVectorSubfieldCarrier p)).coeff 0 = (w k₀).coeff 0 := (coeffEqRange_2 hi (hwr k₀)).symm
  obtain ⟨v, hvImpl⟩ : ∃ v : WittVectorSubfieldCarrier p, w k₀ * v = 1 := ⟨_, hc.mul_val_inv⟩
  obtain ⟨u, starProjectionInProof⟩ : ∃ u : WittVectorSubfieldCarrier p, u = (r k₀ : WittVectorSubfieldCarrier p) * v := ⟨_, rfl⟩
  have huc : u * w k₀ = r k₀ := by rw [starProjectionInProof, mul_assoc, mul_comm v, hvImpl, mul_one]
  have hu : IsUnit u := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero u fun h0 => hk₀ ?_
    have e := congrArg WittVector.constantCoeff huc
    rw [map_mul] at e
    change u.coeff 0 * (w k₀).coeff 0 = ((r k₀ : WittVectorSubfieldCarrier p)).coeff 0 at e
    rw [h0, zero_mul, hrc] at e
    exact e.symm
  have hw : OrthonormalCondition (Matrix.of fun _ : Unit => w) :=
    linearIndependent_unique_iff.2 fun h => hk₀ (by simpa using congrFun h k₀)
  have scale : ξ Z (Matrix.of fun _ : Unit => fun k => u * w k) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) :=
    F.unit Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) (fun _ => u) hZImpl hw fun _ => hu
  rw [← scale]
  have hd : ∀ k, (p : WittVectorSubfieldCarrier p) ^ i ∣ (r k : WittVectorSubfieldCarrier p) - u * w k := by
    intro k
    have e : (r k : WittVectorSubfieldCarrier p) - u * w k = -(w k - r k) + (w k₀ - r k₀) * v * w k := by
      linear_combination (-(w k)) * starProjectionInProof + (-(w k)) * hvImpl
    rw [e]
    exact (hwr k).neg_right.add (((hwr k₀).mul_right _).mul_right _)
  choose y hy using hd
  obtain ⟨x, hx⟩ : ∃ x : A → WittVectorSubfieldCarrier p, x = fun k => if k = k₀ then 0 else y k := ⟨_, rfl⟩
  have hx₀ : x k₀ = 0 := by simp [hx]
  have hCoeffDistinct_7 : (u * w k₀).coeff 0 ≠ 0 := by
    rw [huc, hrc]
    exact hk₀
  have step : ∀ T : Finset A, ξ Z (Matrix.of fun _ : Unit =>
      (fun k => u * w k) + ∑ b ∈ T, ((p : WittVectorSubfieldCarrier p) ^ i * x b) • Pi.single b 1)
          (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => fun k => u * w k) (Pi.single ((), j) 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert b T hbT ih =>
      rw [Finset.sum_insert hbT, add_left_comm, add_comm (((p : WittVectorSubfieldCarrier p) ^ i * x b) • Pi.single b 1)]
      by_cases hb : b = k₀
      · subst hb
        rw [hx₀, mul_zero, zero_smul, add_zero, ih]
      · have zero : (∑ b' ∈ T, ((p : WittVectorSubfieldCarrier p) ^ i * x b') • (Pi.single b' 1 : A → WittVectorSubfieldCarrier p))
            k₀ = 0 := by
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun b' _ => ?_
          by_cases e : b' = k₀
          · subst e
            simp [hx₀]
          · simp [Ne.symm e]
        rw [matrixIdentity_657 F hZImpl (Ne.symm hb) _
            (by rw [Pi.add_apply, zero, add_zero]; exact hCoeffDistinct_7) _ j hj, ih]
  rw [← step Finset.univ]
  congr 2
  funext _ k
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hk : k = k₀
  · subst hk
    rw [hx₀, mul_zero, add_zero]
    exact huc
  · rw [show x k = y k by simp [hx, hk], ← hy k]
    ring

end Rule

theorem polynomialIdentityEqZMod_6 {A : Type} [Fintype A] {j N : ℕ} (h : j ≤ N) (L : A → ℤ) (Z : A → ZMod (p ^ N)) :
    ResidueGeometry.lowDigits p j (∑ β, (L β : ZMod (p ^ N)) * Z β) = ∑ β,
        (L β : ZMod (p ^ j)) * ResidueGeometry.lowDigits p j (Z β) := by
  simp only [ResidueGeometry.polynomialIdentityEqZMod h, map_sum, map_mul, map_intCast]

section Dense
variable [NeZero p] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) (U : Set ℝ) [W.IsDense]

theorem gamIdentity_28 (hγ : IsWindowRangeWeight p (gam U)) {m o : ℕ} (ho : o < m + 1) {L : MixedSampleSpace → ZMod (p ^ (m + 1))}
    (hL : IsUniformLocal fun ω (_ : Unit) => L ω) :
    S.gramEqDet (gam U) (o + 1) (fun _ : Unit => fun ω => ResidueGeometry.lowDigits p (o + 1) (L ω))
        (Pi.single ((), Fin.last o) 1) =
      S.gramEqDet (gam U) (m + 1) (fun _ : Unit => L) (Pi.single ((), ⟨o, ho⟩) 1) := by
  have hL' : IsUniformLocal fun ω (_ : Unit) => ResidueGeometry.lowDigits p (o + 1) (L ω) :=
    polynomialIdentityGt hL (k := fun _ => o + 1) fun _ => by omega
  rw [S.finsuppIdentity_3 hγ hL', S.finsuppIdentity_3 hγ hL, Fin.val_last]
  rw [← S.addIdentityFilterEq (n := m + 1) (j := o + 1) (j' := o + 1) le_rfl (by omega)]
  rfl

end Dense
end LamSubmoduleCondition_9

open LamSubmoduleCondition_9 in
theorem lamCoeff : LamSubmoduleCondition_9 := by
  intro p _ _ W _ D S U lam m _ _ ok o ho ξ finiteIndexInProof hξ hAevalIffEval A _ _ Z w hZImpl hw hr
  choose r hr using hr
  obtain ⟨k₀, hk₀⟩ : ∃ k, (w () k).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact (linearIndependent_unique_iff.1 hw) (funext fun k => h k)
  have hrk : ((r k₀ : WittVectorSubfieldCarrier p)).coeff 0 ≠ 0 := by
    rwa [← coeffEqRange_2 (Nat.succ_ne_zero o) (hr k₀)]
  have hZ' : IsUniformLocal fun ω α => ResidueGeometry.lowDigits p (o + 1) (Z α ω) :=
    polynomialIdentityGt hZImpl (k := fun _ => o + 1) fun _ => by omega
  have low := hAevalIffEval.1.1.congr (fun α ω => ResidueGeometry.lowDigits p (o + 1) (Z α ω)) w
      (Matrix.of fun _ β => (r β : WittVectorSubfieldCarrier p))
    (Pi.single ((), Fin.last o) 1) hZ' hw fun _ l => hr l
  have h1 := low.trans (matrixEqZMod hAevalIffEval.2 hZ' r (isUnitZMod_4 hrk o) _)
  have h2 := (matrixIdentity_854 hξ.2 hZImpl (w ()) r hk₀ (Nat.succ_ne_zero o) hr ⟨o, ho⟩ (by simp)).trans
    (matrixEqZMod hξ.2 hZImpl r (isUnitZMod_4 hrk m) _)
  have e : (fun ω => ∑ β, (r β : ZMod (p ^ (o + 1))) * ResidueGeometry.lowDigits p (o + 1) (Z β ω)) =
      fun ω => ResidueGeometry.lowDigits p (o + 1) (∑ β, (r β : ZMod (p ^ (m + 1))) * Z β ω) :=
    funext fun ω => (polynomialIdentityEqZMod_6 (by omega) r fun β => Z β ω).symm
  rw [e] at h1
  exact h1.trans ((gamIdentity_28 S U ok.pf ho (zModGt_6 hZImpl r (isUnitZMod_4 hrk m))).trans h2.symm)

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace ArithmeticAllDegreesFormCondition_53

variable {p : ℕ}

def toNatSimpAll : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩

@[simp] theorem valueEqZero_630 : toNatSimpAll false = 0 := rfl

@[simp] theorem oneIdentity_147 : toNatSimpAll true = 1 := rfl

theorem finsuppIdentity_7 {m : ℕ} (l : Bool) :
    (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • basisVec (toNatSimpAll k) : VectorModPow p m) =
        basisVec (toNatSimpAll l) := by
  cases l <;> simp

theorem updateEqSubmoduleZMod {m : ℕ} (ι : ℕ ↪ ℕ) (l : Bool) :
    Function.update (fun k : Bool => isHomogeneousIdentity ι (basisVec (toNatSimpAll k) : VectorModPow p m)) l
      (isHomogeneousIdentity ι (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • basisVec (toNatSimpAll k) :
               VectorModPow p m)) =
      submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p m)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 := by
  funext b ω
  cases l <;> cases b <;> simp [submoduleZMod_20, Function.update]

theorem submoduleZModGt_6 [Fact p.Prime] {m : ℕ} (ι : ℕ ↪ ℕ) :
    IsUniformLocal (fun ω b => submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p m)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 b ω) := by
  have h := (matrixZModZModGt (ι := ι) (1 : stableGLModPow p m) 2).comp
    (ResidueGeometry.uniqueApplySymmApply (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (m + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [submoduleZMod_20, ResidueGeometry.column, Equiv.arrowCongr, finTwoEquiv]

variable [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}

theorem lamEqAdd (S : PrimePowerFiltrationSystem D) {γ : ℝ → ℝ≥0} (hγ : IsWindowRangeWeight p γ) (lam : ℝ≥0) {m : ℕ} (ι : ℕ ↪ ℕ)
    {u : VectorModPow p m}
    (hu : SubgroupZModFinrankIdentityCondition u) : S.wittVectorLow γ lam ι (aevalIdentity_2 u) = S.G γ (m + 1) (m + 1) (isHomogeneousIdentity ι u) := by
  rw [show aevalIdentity_2 u = isHomogeneousMemAlgebraMap u (m + 1) from (addEqSpan u).symm, S.lamEqWittVector (submoduleFgSpanSingleton _ _), S.wittVectorEqAdd hγ hu le_rfl]

end ArithmeticAllDegreesFormCondition_53

open ArithmeticAllDegreesFormCondition_53 in
theorem lamHunif : ArithmeticAllDegreesFormCondition_53 := by
  intro lamHunif_4 hz p _ _ W _ D S U lam m hU hI ok o ho ξ finiteIndexInProof ι Za hξ hAevalIffEval hred hDepPos_3 hunif
  classical
  have hNeInProof : ∀ a b, elimBind p a ι 1 ≠ elimBind p b ι 0 := fun a b e => by
    have := ι.injective (congrArg Prod.snd e)
    simp at this
  set X := isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)
  have hAlgebraMapEqBy : ResidueGeometry.IsUniformLocal Za := by
    have := (ResidueGeometry.iffCardSubmoduleIndep.1 hunif).1 false
    convert this using 1
    funext ω
    simp [submoduleZMod_20]
  obtain ⟨I, hI1, hFinTwoEquiv⟩ := hDepPos_3
  obtain ⟨h, hAevalIdentity_4, hh⟩ := ResidueGeometry.conj (Z := isHomogeneousIdentity ι (basisVec 0 : VectorModPow p m)) (Z' := Za)
      (I := insert (elimBind p m ι 0) I)
    (dependsOnSubmoduleSubfield (Finset.mem_insert_self _ _))
        (hFinTwoEquiv.mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))
    (ResidueGeometry.ExportDependsOnTheory.bothInProof (lowDependsOn submoduleSubfield_7) hAlgebraMapEqBy)
  have hd1Impl : Disjoint ({elimBind p m ι 1} : Finset MixedAlphabetIndex) (insert (elimBind p m ι 0) I) := by
    simp [hI1, hNeInProof]
  have hX : ResidueGeometry.moveVar h X = X :=
    ResidueGeometry.Renaming.zIdentity_2 hAevalIdentity_4 hd1Impl.symm (dependsOnSubmoduleSubfield (Finset.mem_singleton_self _))
  obtain ⟨N, hN, hupImpl, hdn⟩ := hξ.1.2 ι toNatSimpAll true (fun k => if k = true then 1 else 0) (by simp)
  rw [updateEqSubmoduleZMod] at hN
  have hM := lamHunif_4 p W (m + 1) (S.gramEqDet (gam U) (m + 1)) ξ _ true N h (submoduleZModGt_6 ι)
    (fun a => (S.lamInProof_3 ok.pf ok.le).zMod_5 _ a h (submoduleZModGt_6 ι))
        (fun w a hw => hξ.2.zMod_5 _ w a h (submoduleZModGt_6 ι) hw) hN
  have heq : (fun α => ResidueGeometry.moveVar h (submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p m)) X 0 α)) =
      submoduleZMod_20 Za X 0 := by
    funext b ω
    cases b
    · simpa [submoduleZMod_20] using congrFun hh ω
    · simpa [submoduleZMod_20] using congrFun hX ω
  rw [heq] at hM
  refine ⟨⟨MatrixZModCondition.map (W.rank_act h) N, hM, ?_, ?_⟩, ?_⟩
  · change h • N.up = _
    rw [hupImpl, finsuppIdentity_7, oneIdentity_147, lamEqAdd S ok.pf lam ι submoduleSubfield_7,
      (S.eqvReflSubmoduleMatrix ok.pf le_rfl).eqv h _ (lowDependsOn submoduleSubfield_7)]
    exact congrArg _ hX
  · change h • N.totalDegreeIffEval = _
    rw [hdn]
    exact (hz p W D S U lam m ι 1 hU hI ok).2 h _ hAevalIdentity_4 hd1Impl
  have hredX : ResidueGeometry.IsUniformLocal fun ω => ResidueGeometry.lowDigits p (o + 1) (X ω) := by
    have := (ResidueGeometry.iffCardSubmoduleIndep.1 (polynomialIdentityGt hunif
        (k := fun _ => o + 1) fun _ => by omega)).1 true
    simpa [submoduleZMod_20] using this
  obtain ⟨h', hHhConj, hh'⟩ := ResidueGeometry.conj (Z := isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o))
      (Z' := fun ω => ResidueGeometry.lowDigits p (o + 1) (X ω))
    (I := {elimBind p o ι 1, elimBind p m ι 1}) (dependsOnSubmoduleSubfield (by simp))
    (fun x y hxy => congrArg (ResidueGeometry.lowDigits p (o + 1))
        (dependsOnSubmoduleSubfield (I := {elimBind p o ι 1, elimBind p m ι 1}) (by simp) hxy))
    (ResidueGeometry.ExportDependsOnTheory.bothInProof (lowDependsOn submoduleSubfield_7) hredX)
  have hd2Impl : Disjoint ({elimBind p o ι 0} : Finset MixedAlphabetIndex) {elimBind p o ι 1, elimBind p m ι 1} := by
    simp [fun a b => (hNeInProof a b).symm]
  have hE0 : ResidueGeometry.moveVar h' (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) = isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o) :=
    ResidueGeometry.Renaming.zIdentity_2 hHhConj hd2Impl.symm (dependsOnSubmoduleSubfield (Finset.mem_singleton_self _))
  obtain ⟨N', hN', hNormIdentity, hDistEqBy_17⟩ := hAevalIffEval.1.2 ι toNatSimpAll false (fun k => if k = false then 1 else 0)
      (by simp)
  rw [updateEqSubmoduleZMod] at hN'
  have hM' := lamHunif_4 p W (o + 1) (S.gramEqDet (gam U) (o + 1)) finiteIndexInProof _ false N' h' (submoduleZModGt_6 ι)
    (fun a => (S.lamInProof_3 ok.pf ok.le).zMod_5 _ a h' (submoduleZModGt_6 ι))
    (fun w a hw => hAevalIffEval.2.zMod_5 _ w a h' (submoduleZModGt_6 ι) hw) hN'
  have heq' : (fun α => ResidueGeometry.moveVar h'
      (submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o)) 0 α)) =
      fun b ω => ResidueGeometry.lowDigits p (o + 1) (submoduleZMod_20 Za X 0 b ω) := by
    funext b ω
    cases b
    · simpa [submoduleZMod_20] using (congrFun hE0 ω).trans (congrFun hred ω).symm
    · simpa [submoduleZMod_20] using congrFun hh' ω
  rw [heq'] at hM'
  refine ⟨MatrixZModCondition.map (W.rank_act h') N', hM', ?_, ?_⟩
  · change h' • N'.up = _
    rw [hNormIdentity, finsuppIdentity_7, valueEqZero_630, lamEqAdd S ok.pf lam ι submoduleSubfield_7,
      (S.eqvReflSubmoduleMatrix ok.pf le_rfl).eqv h' _ (lowDependsOn submoduleSubfield_7), hE0]
  · change h' • N'.totalDegreeIffEval = _
    rw [hDistEqBy_17]
    exact (hz p W D S U lam o ι 0 hU hI ok).2 h' _ hHhConj hd2Impl

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end
