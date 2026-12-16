module
public import P.Framework.SubmoduleSystems.MeasuredSystems.OverValuationCondition
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.DepCondition
open SubmoduleSystem SubmoduleSystem.Sub
universe u
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} (P : ℕ → M.Sub Unit) {ι κ : Type}

def cardEqLinearMap (q : ℕ) : Submodule R M.W := (P q).1.comap (LinearMap.pi fun _ => LinearMap.id)

abbrev SingleIdentityCondition : Type u := ∀ q, M.W ⧸ cardEqLinearMap P q

def transitionMapImpl (ι : Type) : (ℕ → ι → M.W) →ₗ[R] ι → SingleIdentityCondition P where
  toFun y k q := Submodule.Quotient.mk (y q k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem surjectiveTransitionMap : Function.Surjective (transitionMapImpl P ι) := fun x => by
  choose y hy using fun k q => Submodule.Quotient.mk_surjective (cardEqLinearMap P q) (x k q)
  exact ⟨fun q k => y k q, funext₂ hy⟩

def submoduleInProof_217 (A : ℕ → M.Sub ι) : Submodule R (ι → SingleIdentityCondition P) :=
  (Submodule.pi Set.univ fun q => (A q).1).map (transitionMapImpl P ι)

theorem transitionMapMemSubmodule {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} (h : ∀ q, y q ∈ (A q).1) : transitionMapImpl P ι y ∈ submoduleInProof_217 P A :=
  Submodule.mem_map_of_mem (Submodule.mem_pi.2 fun q _ => h q)

variable [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem arithmeticActionEqTransitionMap (t : Matrix κ ι R) (y : ℕ → ι → M.W) :
    arithmeticAction (SingleIdentityCondition P) t (transitionMapImpl P ι y) = transitionMapImpl P κ fun q => arithmeticAction M.W t (y q) := by
  funext k q
  simp [transitionMapImpl, arithmeticActionEqSum, ← Submodule.mkQ_apply, map_sum]

theorem transitionMapIffSub {y z : ℕ → ι → M.W} : transitionMapImpl P ι y = transitionMapImpl P ι z ↔ ∀ q, y q - z q ∈ ((P q).pow ι).1 := by
  refine ⟨fun h q => aevalMemSubmodule_3.2 fun k => (Submodule.Quotient.eq (cardEqLinearMap P q)).1 (congrFun (congrFun h k) q),
    fun h => funext₂ fun k q => (Submodule.Quotient.eq (cardEqLinearMap P q)).2 (aevalMemSubmodule_3.1 (h q) k)⟩

theorem transitionMapIff_2 {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} :
    transitionMapImpl P ι y ∈ submoduleInProof_217 P A ↔ ∀ q, y q ∈ (A q ⊔ (P q).pow ι).1 := by
  refine ⟨fun ⟨x, hx, e⟩ q => ?_, fun h => ?_⟩
  · exact Submodule.mem_sup.2 ⟨x q, Submodule.mem_pi.1 hx q trivial, y q - x q,
       (transitionMapIffSub P).1 e.symm q, add_sub_cancel _ _⟩
  · choose a ha b hb e using fun q => Submodule.mem_sup.1 (h q)
    refine ⟨a, Submodule.mem_pi.2 fun q _ => ha q, ((transitionMapIffSub P).2 fun q => ?_).symm⟩
    simpa only [← e q, add_sub_cancel_left] using hb q

theorem submoduleIff_55 {A B : ℕ → M.Sub ι} : submoduleInProof_217 P A ≤ submoduleInProof_217 P B ↔ ∀ q, A q ≤ B q ⊔ (P q).pow ι := by
  constructor
  · intro h q a ha
    simpa using (transitionMapIff_2 P).1 (h (transitionMapMemSubmodule P (y := Pi.single q a) fun q' => by
      by_cases e : q' = q <;> simp [e, ha])) q
  · rintro h _ ⟨y, hy, rfl⟩
    exact (transitionMapIff_2 P).2 fun q => h q (Submodule.mem_pi.1 hy q trivial)

theorem submoduleIdentity_158 (A : ℕ → M.Sub ι) : submoduleInProof_217 P (fun q => A q ⊔ (P q).pow ι) = submoduleInProof_217 P A :=
  le_antisymm ((submoduleIff_55 P).2 fun _ => le_rfl) ((submoduleIff_55 P).2 fun _ => le_sup_left.trans le_sup_left)

theorem submoduleEqBot : submoduleInProof_217 P (fun _ => (⊥ : M.Sub ι)) = ⊥ := by simp [submoduleInProof_217]

theorem submoduleIdentity_72 (A B : ℕ → M.Sub ι) : submoduleInProof_217 P (fun q => A q ⊔ B q) = submoduleInProof_217 P A ⊔ submoduleInProof_217 P B := by
  refine le_antisymm ?_ (sup_le ((submoduleIff_55 P).2 fun _ => le_sup_left.trans le_sup_left)
    ((submoduleIff_55 P).2 fun _ => le_sup_right.trans le_sup_left))
  rintro _ ⟨y, hy, rfl⟩
  choose a ha b hb e using fun q => Submodule.mem_sup.1 (Submodule.mem_pi.1 hy q trivial)
  obtain rfl : a + b = y := funext e
  rw [map_add]
  exact Submodule.add_mem_sup (transitionMapMemSubmodule P ha) (transitionMapMemSubmodule P hb)

theorem submoduleIdentity_63 (t : Matrix κ ι R) (A : ℕ → M.Sub ι) :
    submoduleInProof_217 P (fun q => (A q).map t) = (submoduleInProof_217 P A).map (arithmeticAction (SingleIdentityCondition P) t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    choose x hx e using fun q => Sub.specIffTop.1 (Submodule.mem_pi.1 hy q trivial)
    rw [← funext e, ← arithmeticActionEqTransitionMap]
    exact Submodule.mem_map_of_mem (transitionMapMemSubmodule P hx)
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [arithmeticActionEqTransitionMap]
    exact transitionMapMemSubmodule P fun q => Sub.specIffTop.2 ⟨x q, Submodule.mem_pi.1 hx q trivial, rfl⟩

structure SubAntiAntitoneTowData (A : ℕ → M.Sub ι) : Prop where
  anti : Antitone A
  ge : ∀ q, (P q).pow ι ≤ A q

variable {P} {A B : ℕ → M.Sub ι} {C : ℕ → M.Sub κ}

theorem SubAntiAntitoneTowData.limIdentity_3 (hA : SubAntiAntitoneTowData P A) (q : ℕ) : A q ⊔ (P q).pow ι = A q := sup_eq_left.2 (hA.ge q)
theorem SubAntiAntitoneTowData.degreeOfLeN (hA : SubAntiAntitoneTowData P A) (hB : SubAntiAntitoneTowData P B) : SubAntiAntitoneTowData P fun q => A q ⊓ B q :=
  ⟨fun _ _ h => inf_le_inf (hA.anti h) (hB.anti h), fun q => le_inf (hA.ge q) (hB.ge q)⟩
theorem SubAntiAntitoneTowData.comapSubmodule (t : Matrix κ ι R) (hC : SubAntiAntitoneTowData P C) : SubAntiAntitoneTowData P fun q => (C q).comap t :=
  ⟨fun _ _ h => Sub.monotoneSetoid t (hC.anti h), fun q => comapSubmoduleIff.1 ((arithmeticActionSumMemLe t _).trans (hC.ge q))⟩
theorem supLeSupSpanBoundGt (hP : Antitone P) (hA : Antitone A) : SubAntiAntitoneTowData P fun q => A q ⊔ (P q).pow ι :=
  ⟨fun _ _ h => sup_le_sup (hA h) (Sub.spanBound_2 (hP h)), fun _ => le_sup_right⟩

private theorem submoduleIff_76 (hB : SubAntiAntitoneTowData P B) : submoduleInProof_217 P A ≤ submoduleInProof_217 P B ↔ ∀ q, A q ≤ B q := by
  simp only [submoduleIff_55, hB.limIdentity_3]

private theorem transitionMapIff_3 (hA : SubAntiAntitoneTowData P A) {y : ℕ → ι → M.W} : transitionMapImpl P ι y ∈ submoduleInProof_217 P A ↔ ∀ q, y q ∈ (A q).1 := by
  simp only [transitionMapIff_2, hA.limIdentity_3]

theorem submoduleIdentity_62 (hA : SubAntiAntitoneTowData P A) (hB : SubAntiAntitoneTowData P B) :
    submoduleInProof_217 P (fun q => A q ⊓ B q) = submoduleInProof_217 P A ⊓ submoduleInProof_217 P B := by
  refine le_antisymm (le_inf ((submoduleIff_76 hA).2 fun _ => inf_le_left)
    ((submoduleIff_76 hB).2 fun _ => inf_le_right)) ?_
  rintro x ⟨h₁, h₂⟩
  obtain ⟨y, rfl⟩ := surjectiveTransitionMap P x
  exact transitionMapMemSubmodule P fun q => Submodule.mem_inf.2 ⟨(transitionMapIff_3 hA).1 h₁ q, (transitionMapIff_3 hB).1 h₂ q⟩

theorem submoduleIdentity_56 (t : Matrix κ ι R) (hC : SubAntiAntitoneTowData P C) :
    submoduleInProof_217 P (fun q => (C q).comap t) = (submoduleInProof_217 P C).comap (arithmeticAction (SingleIdentityCondition P) t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    rw [Submodule.mem_comap, arithmeticActionEqTransitionMap]
    exact transitionMapMemSubmodule P fun q => Submodule.mem_pi.1 hy q trivial
  · intro x hx
    obtain ⟨y, rfl⟩ := surjectiveTransitionMap P x
    rw [Submodule.mem_comap, arithmeticActionEqTransitionMap, transitionMapIff_3 hC] at hx
    exact transitionMapMemSubmodule P hx

variable (P) in
def submoduleInProof_43 (ι : Type) : Set (Submodule R (ι → SingleIdentityCondition P)) :=
  {S | ∃ A : ℕ → M.Sub ι, (Antitone fun q => (A q).1) ∧ submoduleInProof_217 P A = S}

theorem submoduleEqS_4 (hP : Antitone P) {S : Submodule R (ι → SingleIdentityCondition P)} (h : S ∈ submoduleInProof_43 P ι) :
    ∃ A, SubAntiAntitoneTowData P A ∧ submoduleInProof_217 P A = S := by
  obtain ⟨A, hA, rfl⟩ := h
  exact ⟨_, supLeSupSpanBoundGt hP fun _ _ h => hA h, submoduleIdentity_158 P A⟩

theorem rangeGt (hP : Antitone P) : SubmoduleBotMemInfMemBotMemData R (SingleIdentityCondition P) (submoduleInProof_43 P) where
  bot_mem ι _ := ⟨fun _ => ⊥, antitone_const, submoduleEqBot P⟩
  inf_mem hS hT := by
    obtain ⟨A, hA, rfl⟩ := submoduleEqS_4 hP hS
    obtain ⟨B, hB, rfl⟩ := submoduleEqS_4 hP hT
    exact ⟨_, fun _ _ h => (hA.degreeOfLeN hB).anti h, submoduleIdentity_62 hA hB⟩
  sup_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨_, fun _ _ h => sup_le_sup (hA h) (hB h), submoduleIdentity_72 P A B⟩
  map_mem := by
    rintro ι κ _ _ t _ ⟨A, hA, rfl⟩
    exact ⟨_, fun _ _ h => Sub.monoIdentity t (hA h), submoduleIdentity_63 P t A⟩
  aMemComap t _ hS := by
    obtain ⟨C, hC, rfl⟩ := submoduleEqS_4 hP hS
    exact ⟨_, fun _ _ h => (hC.comapSubmodule t).anti h, submoduleIdentity_56 t hC⟩

abbrev linearIndependentEqInl (hP : Antitone P) : SubmoduleSystem.{u} R := SubmoduleSystem.subringLinearMap (SingleIdentityCondition P) (submoduleInProof_43 P) (rangeGt hP)

variable (hP : Antitone P)

def mk (A : ℕ → M.Sub ι) (hA : Antitone A) : (linearIndependentEqInl hP).Sub ι := ⟨submoduleInProof_217 P A, A, hA, rfl⟩

def tow (S : (linearIndependentEqInl hP).Sub ι) : ℕ → M.Sub ι := (submoduleEqS_4 hP S.2).choose

theorem towInProof (S : (linearIndependentEqInl hP).Sub ι) : SubAntiAntitoneTowData P (tow hP S) := (submoduleEqS_4 hP S.2).choose_spec.1
theorem submoduleIdentity_187 (S : (linearIndependentEqInl hP).Sub ι) : submoduleInProof_217 P (tow hP S) = S.1 := (submoduleEqS_4 hP S.2).choose_spec.2
theorem towIdentity {S : (linearIndependentEqInl hP).Sub ι} (h : submoduleInProof_217 P A = S.1) (q : ℕ) : tow hP S q = A q ⊔ (P q).pow ι := by
  have hT := towInProof hP S
  exact le_antisymm ((submoduleIff_55 P).1 ((submoduleIdentity_187 hP S).trans h.symm).le q)
    (sup_le ((submoduleIff_76 hT).1 (h.trans (submoduleIdentity_187 hP S).symm).le q) (hT.ge q))
theorem towBound {S T : (linearIndependentEqInl hP).Sub ι} (h : S ≤ T) (q : ℕ) : tow hP S q ≤ tow hP T q := by
  exact (submoduleIff_76 (towInProof hP T)).1 (by rwa [submoduleIdentity_187, submoduleIdentity_187]) q
private theorem towIdentity_5 (hA : SubAntiAntitoneTowData P A) {S : (linearIndependentEqInl hP).Sub ι} (h : submoduleInProof_217 P A = S.1) (q : ℕ) : tow hP S q = A q :=
  (towIdentity hP h q).trans (hA.limIdentity_3 q)
theorem towIdentity_3 (S T : (linearIndependentEqInl hP).Sub ι) (q : ℕ) : tow hP (S ⊓ T) q = tow hP S q ⊓ tow hP T q :=
  towIdentity_5 hP ((towInProof hP S).degreeOfLeN (towInProof hP T))
    (by rw [submoduleIdentity_62 (towInProof hP S) (towInProof hP T), submoduleIdentity_187, submoduleIdentity_187]; rfl) q
theorem towIdentity_2 (t : Matrix κ ι R) (T : (linearIndependentEqInl hP).Sub κ) (q : ℕ) :
    tow hP (T.comap t) q = (tow hP T q).comap t :=
  towIdentity_5 hP ((towInProof hP T).comapSubmodule t) (by rw [submoduleIdentity_56 t (towInProof hP T), submoduleIdentity_187]; rfl) q
theorem towIdentity_4 (t : Matrix κ ι R) (S : (linearIndependentEqInl hP).Sub ι) (T : (linearIndependentEqInl hP).Sub κ) (q : ℕ) :
    tow hP (S.map t ⊔ T) q = (tow hP S q).map t ⊔ tow hP T q := by
  rw [towIdentity hP (A := fun q => (tow hP S q).map t ⊔ tow hP T q)
    (by rw [submoduleIdentity_72, submoduleIdentity_63, submoduleIdentity_187, submoduleIdentity_187]; rfl) q,
    sup_assoc, (towInProof hP T).limIdentity_3]

end ArithmeticProofFramework.DepCondition
