module

public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.IteratedPreimage
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.MapPosPart
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DerivationIntermediateFieldCondition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (e : BinaryForms.TopIntSmulSubData M) {S T : M.Sub Unit}

def mulMemLinearMap (e : BinaryForms.TopIntSmulSubData M) : Finset ℤ := Finset.Icc (-(e.R : ℤ)) e.R

private theorem submoduleSystemLeT (u : M.toSubmoduleSystem.subalgebraEnd) (s : Finset ℤ) {A : ℤ → M.Sub Unit}
    (h : ∀ m ∈ s, (A m).subInProof_3 u ≤ T) : SubmoduleSystem.Sub.subInProof_3 u (s.sup A) ≤ T :=
  (SubmoduleSystem.Sub.galoisConnectionSub u).l_le (Finset.sup_le fun m hm => (SubmoduleSystem.Sub.galoisConnectionSub u).le_u (h m hm))

private theorem aevalEqU {f : M.toSubmoduleSystem.subalgebraEnd} (hf : f * f = f) {x : Unit → M.W}
    (hx : x ∈ (SubmoduleSystem.Sub.subInProof_3 f (⊤ : M.Sub Unit)).1) : (fun i => f.1 (x i)) = x := by
  obtain ⟨y, -, rfl⟩ := hx
  exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val hf) (y i)

private theorem tEqPolynomial : ∃ π : ℤ → M.toSubmoduleSystem.subalgebraEnd,
    (∀ m (S : M.Sub Unit), S ⊓ iteratedPreimage e m ≤ S.subInProof_3 (π m)) ∧
    (∀ m (S : M.Sub Unit), S.subInProof_3 (π m) ≤ iteratedPreimage e m) ∧
    (∀ m (S : M.Sub Unit), S ≤ iteratedPreimage e m → S.subInProof_3 (π m) ≤ S) ∧
    (∀ m m' (S : M.Sub Unit), m ≠ m' → S ≤ iteratedPreimage e m' → S.subInProof_3 (π m) ≤ ⊥) ∧
    (∀ S : M.Sub Unit, S ≤ (mulMemLinearMap e).sup fun m => S.subInProof_3 (π m)) ∧
    ∀ S : M.Sub Unit, L2Filtration.PairingsCancelAt e.z e.z' S ↔ ∀ m, S.subInProof_3 (π m) ≤ S := by
  obtain ⟨π, idem, supportIdentity, sum, evalDistinct, -, -, comapBound⟩ := e.iccIff
  have hSubmoduleSystemEqIteratedPreimage : ∀ m, SubmoduleSystem.Sub.subInProof_3 (π m) ⊤ = iteratedPreimage e m := evalDistinct
  have mem : ∀ m x, x ∈ (iteratedPreimage e m).1 → x ∈ (SubmoduleSystem.Sub.subInProof_3 (π m) (⊤ : M.Sub Unit)).1 :=
    fun m x hx => by rwa [hSubmoduleSystemEqIteratedPreimage]
  refine ⟨π, fun m S x hx => ⟨x, hx.1, aevalEqU (idem m) (mem m x hx.2)⟩,
    fun m S => (SubmoduleSystem.Sub.monotoneLLe _ le_top).trans (hSubmoduleSystemEqIteratedPreimage m).le, fun m S hS => ?_,
    fun m m' S hmm hS => ?_, fun S => ?_, comapBound⟩
  · rintro _ ⟨x, hx, rfl⟩
    show (fun i => (π m).1 (x i)) ∈ S.1
    rwa [aevalEqU (idem m) (mem m x (hS hx))]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, -, rfl⟩ := mem m' x (hS hx)
    refine SubmoduleSystem.Sub.subIff_3.2 (funext fun i => ?_)
    exact LinearMap.congr_fun (congrArg Subtype.val (supportIdentity m m' hmm)) (y i)
  · have key (s : Finset ℤ) : S.subInProof_3 (∑ m ∈ s, π m) ≤ s.sup fun m => S.subInProof_3 (π m) := by
      induction s using Finset.induction_on with
      | empty => simp [SubmoduleSystem.Sub.botIdentity]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sup_insert]
        exact (SubmoduleSystem.Sub.addBound_11 _ _ S).trans (sup_le_sup_left ih _)
    simpa only [show ∑ m ∈ mulMemLinearMap e, π m = 1 from sum, SubmoduleSystem.Sub.aIdentity_4] using key (mulMemLinearMap e)

variable {e}
theorem sEqSup (hS : L2Filtration.PairingsCancelAt e.z e.z' S) :
    S = (mulMemLinearMap e).sup fun m => S ⊓ iteratedPreimage e m := by
  obtain ⟨π, -, evalDistinct, -, -, cover, comapBound⟩ := tEqPolynomial e
  exact le_antisymm ((cover S).trans (Finset.sup_mono_fun fun m _ => le_inf ((comapBound S).1 hS m)
    (evalDistinct m S))) (Finset.sup_le fun m _ => inf_le_left)

section ClsPrimesCondition
variable (s : Finset ℤ) {A : ℤ → M.Sub Unit} (hA : ∀ m, A m ≤ iteratedPreimage e m)
include hA
theorem supEqBot (m : ℤ) : s.sup A ⊓ iteratedPreimage e m = if m ∈ s then A m else ⊥ := by
  obtain ⟨π, sub, -, self, supportIdentity, -, -⟩ := tEqPolynomial e
  refine le_antisymm ((sub m _).trans (submoduleSystemLeT _ s fun k hk => ?_)) ?_
  · by_cases injRingHom : k = m
    · subst injRingHom; simpa only [hk, ↓reduceIte] using self k _ (hA k)
    · exact (supportIdentity m k _ (Ne.symm injRingHom) (hA k)).trans bot_le
  · split_ifs with hm
    exacts [le_inf (Finset.le_sup hm) (hA m), bot_le]

theorem fixSupportIdentity (m : ℤ) : L2Filtration.PairingsCancelAt e.z e.z' (A m) := by
  obtain ⟨π, -, -, self, supportIdentity, -, comapBound⟩ := tEqPolynomial e
  refine (comapBound _).2 fun k => ?_
  by_cases injRingHom : k = m
  · exact injRingHom ▸ self k _ (hA k)
  · exact (supportIdentity k m _ injRingHom (hA m)).trans bot_le

theorem supInProof_2 : L2Filtration.PairingsCancelAt e.z e.z' (s.sup A) :=
  e.topInProof.supInProof s fun m _ => fixSupportIdentity hA m

theorem supEqSum : val (s.sup A) = ∑ m ∈ s, val (A m) := by
  induction s using Finset.induction_on with
  | empty => simp [CompleteRankLattice.val_bot]
  | insert a s ha ih =>
    have meet : A a ⊓ s.sup A = ⊥ := le_bot_iff.1 <| (le_inf inf_le_right
      (inf_le_left.trans (hA a))).trans_eq (by simpa [ha] using supEqBot s hA a)
    have := RealValuedLattice.val_sup_add_val_inf (A a) (s.sup A)
    rw [meet, CompleteRankLattice.val_bot] at this
    rw [Finset.sup_insert, Finset.sum_insert ha, ← ih]
    linarith

end ClsPrimesCondition

theorem supEqTop (e : BinaryForms.TopIntSmulSubData M) : (mulMemLinearMap e).sup (iteratedPreimage e) = ⊤ := by
  simpa using (sEqSup e.topInProof.mapInProof).symm

theorem iteratedPreimageEqBot {m : ℤ} (hm : m ∉ mulMemLinearMap e) : iteratedPreimage e m = ⊥ := by
  simpa [supEqTop, hm] using supEqBot (mulMemLinearMap e) (fun k => le_refl (iteratedPreimage e k)) m

theorem iteratedPreimageIdentity (hS : L2Filtration.PairingsCancelAt e.z e.z' S) :
    val S = ∑ m ∈ mulMemLinearMap e, val (S ⊓ iteratedPreimage e m) :=
  (congrArg val (sEqSup hS)).trans (supEqSum _ fun m => inf_le_right)

theorem sEqT (hS : L2Filtration.PairingsCancelAt e.z e.z' S) (hT : L2Filtration.PairingsCancelAt e.z e.z' T)
    (h : ∀ m ∈ mulMemLinearMap e, S ⊓ iteratedPreimage e m = T ⊓ iteratedPreimage e m) : S = T :=
  (sEqSup hS).trans ((Finset.sup_congr rfl h).trans (sEqSup hT).symm)

def sumMemSubmodule_2 (e : BinaryForms.TopIntSmulSubData M) (m : ℤ) : M.Sub Unit := ((mulMemLinearMap e).erase m).sup (iteratedPreimage e)

theorem iteratedPreimageEqBot_2 (e : BinaryForms.TopIntSmulSubData M) (m : ℤ) : iteratedPreimage e m ⊓ sumMemSubmodule_2 e m = ⊥ := by
  simpa [sumMemSubmodule_2, inf_comm] using supEqBot ((mulMemLinearMap e).erase m) (fun k => le_refl (iteratedPreimage e k)) m

theorem sEqIteratedPreimage (hS : L2Filtration.PairingsCancelAt e.z e.z' S) (m : ℤ) :
    S = (S ⊓ iteratedPreimage e m) ⊔ (S ⊓ sumMemSubmodule_2 e m) := by
  refine le_antisymm ((sEqSup hS).le.trans (Finset.sup_le fun k hk => ?_))
    (sup_le inf_le_left inf_le_left)
  by_cases injRingHom : k = m
  · exact injRingHom ▸ le_sup_left
  · exact (inf_le_inf_left S (Finset.le_sup (f := iteratedPreimage e) (Finset.mem_erase.2 ⟨injRingHom, hk⟩))).trans
      le_sup_right

theorem iteratedPreimage_3 {n n' : M.F} (h : L2Filtration.IsOpposite n n') (hz : L2Filtration.PairingsCancelOnSteps n n' e.z)
    (hz' : L2Filtration.PairingsCancelOnSteps n n' e.z') (m : ℤ) : L2Filtration.PairingsCancelAt n n' (iteratedPreimage e m) :=
  (h.unfoldMatrixNonpos (hz _) (hz' _)).2

theorem iteratedPreimageHz {n n' : M.F} (h : L2Filtration.IsOpposite n n') (hz : L2Filtration.PairingsCancelOnSteps n n' e.z)
    (hz' : L2Filtration.PairingsCancelOnSteps n n' e.z') (m : ℤ) : L2Filtration.PairingsCancelAt n n' (sumMemSubmodule_2 e m) :=
  h.supInProof _ fun k _ => iteratedPreimage_3 h hz hz' k

theorem matrixIdentity_189 (hS : L2Filtration.PairingsCancelAt e.z e.z' S) {x : M.F} (hx : L2Filtration.PairingsCancelOnSteps e.z e.z' x) :
    conePairing (L2Filtration.ofLatticeElement S) x = ∑ m ∈ mulMemLinearMap e, conePairing (L2Filtration.ofLatticeElement (S ⊓ iteratedPreimage e m)) x := by
  simp only [L2Filtration.stepIdentity_3]
  rw [← integral_finsetSum _ fun m _ => L2Filtration.integrableGtStep _ _]
  congr 1 with a
  rw [Finset.sum_sub_distrib, iteratedPreimageIdentity (e.topInProof.unfoldMatrixNonpos hS (hx a)).2]
  congr 1
  · exact Finset.sum_congr rfl fun m _ => by rw [inf_right_comm]
  · split_ifs
    exacts [iteratedPreimageIdentity hS, Finset.sum_const_zero.symm]

theorem matrixIdentity_393 {x y : M.F} (h : ∀ a, x.step a ⊓ S = y.step a ⊓ S) :
    conePairing (L2Filtration.ofLatticeElement S) x = conePairing (L2Filtration.ofLatticeElement S) y := by
  simp only [L2Filtration.stepIdentity_3, inf_comm S, h]

end ArithmeticProofFramework.ResidueGeometry
