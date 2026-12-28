import CampCite.Export.JsonLeafProofs

namespace CampCite.Export.Proofs

open CampCite.Export

private theorem hasKey_append_false (acc : List (String × JsonVal))
    (kvs : List (String × JsonVal)) (h : ∀ p ∈ kvs, hasKey p.1 acc = false)
    (hNoDup : noDupKeys kvs = true) :
    match kvs with
    | [] => True
    | (k1, v1) :: rest =>
      hasKey k1 acc = false ∧
      (∀ p ∈ rest, hasKey p.1 ((k1, v1) :: acc) = false) ∧
      noDupKeys rest = true := by
  cases kvs with
  | nil => trivial
  | cons p rest =>
    rcases p with ⟨k1, v1⟩
    simp only [noDupKeys, Bool.and_eq_true, Bool.not_eq_true'] at hNoDup
    refine ⟨h (k1, v1) (by simp), ?_, hNoDup.2⟩
    intro q hq
    have hNotInAcc := h q (List.mem_cons_of_mem _ hq)
    have hNe : (k1 == q.1) = false := by
      by_cases heq : (k1 == q.1) = true
      . have hEqStr : k1 = q.1 := beq_iff_eq.mp heq
        have hAny : hasKey k1 rest = true := by
          unfold hasKey
          rw [List.any_eq_true]
          exact ⟨q, hq, by rw [hEqStr]; exact beq_self_eq_true _⟩
        rw [hAny] at hNoDup
        cases hNoDup.1
      . exact Bool.eq_false_iff.mpr heq
    simp only [hasKey, List.any_cons, hNe, Bool.false_or]
    exact hNotInAcc

private theorem parseArrWith_printListChars (maxElems : Nat)
    (step : List Char → Except WireError (JsonVal × List Char))
    (xs : List JsonVal) (hNe : xs ≠ [])
    (fuel count : Nat) (acc : List JsonVal) (rest : List Char)
    (hFuel : fuel >= xs.length)
    (hCount : count + xs.length <= maxElems)
    (hStep : ∀ x ∈ xs, ∀ tail, noLeadingDigit tail →
      step (printJsonChars x ++ tail) = .ok (x, tail)) :
    parseArrWith maxElems step fuel (printListChars xs ++ ']' :: rest) acc count =
      .ok (.jarr (acc.reverse ++ xs), rest) := by
  induction xs generalizing fuel count acc with
  | nil => exact absurd rfl hNe
  | cons x tail ih =>
    cases fuel with
    | zero => simp at hFuel
    | succ fuel' =>
      have hNotGe : ¬(count >= maxElems) := by simp only [List.length_cons] at hCount; omega
      cases tail with
      | nil =>
        simp only [printListChars, parseArrWith, hNotGe, ↓reduceIte]
        rw [hStep x (by simp) (']' :: rest) rfl]
        dsimp only
        rw [skipWs_rbrack]
        simp [List.reverse_cons]
      | cons y ys =>
        simp only [printListChars, List.append_assoc, List.cons_append, parseArrWith, hNotGe, ↓reduceIte]
        rw [hStep x (by simp) (',' :: (printListChars (y :: ys) ++ ']' :: rest)) rfl]
        dsimp only
        rw [skipWs_comma]
        simp only
        have hFuel' : fuel' >= (y :: ys).length := by simp at hFuel ⊢; omega
        have hCount' : (count + 1) + (y :: ys).length <= maxElems := by simp at hCount ⊢; omega
        have hStep' : ∀ z ∈ y :: ys, ∀ t, noLeadingDigit t → step (printJsonChars z ++ t) = .ok (z, t) :=
          fun z hz => hStep z (List.mem_cons_of_mem x hz)
        rw [ih (by simp) fuel' (count + 1) (x :: acc) hFuel' hCount' hStep']
        simp [List.reverse_cons, List.append_assoc]

private theorem parseObjWith_printObjChars (maxStrLen maxElems : Nat)
    (step : List Char → Except WireError (JsonVal × List Char))
    (kvs : List (String × JsonVal)) (hNe : kvs ≠ [])
    (fuel count : Nat) (acc : List (String × JsonVal)) (rest : List Char)
    (hFuel : fuel >= kvs.length)
    (hCount : count + kvs.length <= maxElems)
    (hNoDup : noDupKeys kvs = true)
    (hDisj : ∀ p ∈ kvs, hasKey p.1 acc = false)
    (hKeys : ∀ p ∈ kvs, p.1.toList.length <= maxStrLen)
    (hStep : ∀ p ∈ kvs, ∀ tail, noLeadingDigit tail →
      step (printJsonChars p.2 ++ tail) = .ok (p.2, tail)) :
    parseObjWith maxStrLen maxElems step fuel (printObjChars kvs ++ '}' :: rest) acc count =
      .ok (.jobj (acc.reverse ++ kvs), rest) := by
  induction kvs generalizing fuel count acc with
  | nil => exact absurd rfl hNe
  | cons p tail ih =>
    rcases p with ⟨k, v⟩
    cases fuel with
    | zero => simp at hFuel
    | succ fuel' =>
      have hNotGe : ¬(count >= maxElems) := by simp only [List.length_cons] at hCount; omega
      have hDisjStep := hasKey_append_false acc ((k, v) :: tail) hDisj hNoDup
      have hNotInAcc : hasKey k acc = false := hDisjStep.1
      have hNextDisj : ∀ q ∈ tail, hasKey q.1 ((k, v) :: acc) = false := hDisjStep.2.1
      have hNextNoDup : noDupKeys tail = true := hDisjStep.2.2
      have hKLen : 0 + k.toList.length <= maxStrLen := by
        have := hKeys (k, v) (by simp); dsimp only at this; omega
      cases tail with
      | nil =>
        simp only [printObjChars, escapeJsonStringChars, List.cons_append, List.append_assoc,
          List.nil_append, parseObjWith, hNotGe, ↓reduceIte, skipWs_quote]
        have hStr := parseStringChars_escapeChars maxStrLen k.toList
          ((escapeChars k.toList ++ '"' :: ':' :: (printJsonChars v ++ '}' :: rest)).length + 1)
          (':' :: (printJsonChars v ++ '}' :: rest)) [] 0 (by simp) hKLen
        simp only [List.reverse_nil, List.nil_append, String.ofList_toList] at hStr
        rw [hStr]
        dsimp only
        simp only [hNotInAcc, Bool.false_eq_true, ↓reduceIte, skipWs_colon]
        rw [hStep (k, v) (by simp) ('}' :: rest) rfl]
        dsimp only
        rw [skipWs_rbrace]
        simp [List.reverse_cons]
      | cons q qs =>
        simp only [printObjChars, escapeJsonStringChars, List.cons_append, List.append_assoc,
          List.nil_append, parseObjWith, hNotGe, ↓reduceIte, skipWs_quote]
        have hStr := parseStringChars_escapeChars maxStrLen k.toList
          ((escapeChars k.toList ++ '"' :: ':' :: (printJsonChars v ++ ',' :: (printObjChars (q :: qs) ++ '}' :: rest))).length + 1)
          (':' :: (printJsonChars v ++ ',' :: (printObjChars (q :: qs) ++ '}' :: rest))) [] 0 (by simp) hKLen
        simp only [List.reverse_nil, List.nil_append, String.ofList_toList] at hStr
        rw [hStr]
        dsimp only
        simp only [hNotInAcc, Bool.false_eq_true, ↓reduceIte, skipWs_colon]
        rw [hStep (k, v) (by simp) (',' :: (printObjChars (q :: qs) ++ '}' :: rest)) rfl]
        dsimp only
        rw [skipWs_comma]
        simp only
        have hFuel' : fuel' >= (q :: qs).length := by simp at hFuel ⊢; omega
        have hCount' : (count + 1) + (q :: qs).length <= maxElems := by simp at hCount ⊢; omega
        have hKeys' : ∀ r ∈ q :: qs, r.1.toList.length <= maxStrLen :=
          fun r hr => hKeys r (List.mem_cons_of_mem _ hr)
        have hStep' : ∀ r ∈ q :: qs, ∀ t, noLeadingDigit t → step (printJsonChars r.2 ++ t) = .ok (r.2, t) :=
          fun r hr => hStep r (List.mem_cons_of_mem _ hr)
        rw [ih (by simp) fuel' (count + 1) ((k, v) :: acc) hFuel' hCount' hNextNoDup hNextDisj hKeys' hStep']
        simp [List.reverse_cons, List.append_assoc]

private theorem jsonListWellFormed_mem (b : JsonBounds) (d : Nat) (xs : List JsonVal)
    (h : jsonListWellFormed b d xs = true) :
    ∀ x ∈ xs, jsonWellFormed b d x = true := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [jsonListWellFormed, Bool.and_eq_true] at h
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hMem
    . exact h.1
    . exact ih h.2 x hMem

private theorem jsonObjWellFormed_mem (b : JsonBounds) (d : Nat) (kvs : List (String × JsonVal))
    (h : jsonObjWellFormed b d kvs = true) :
    ∀ p ∈ kvs, p.1.toList.length <= b.maxStringLen ∧ jsonWellFormed b d p.2 = true := by
  induction kvs with
  | nil => intro p hp; cases hp
  | cons q qs ih =>
    rcases q with ⟨k, v⟩
    simp only [jsonObjWellFormed, Bool.and_eq_true, decide_eq_true_eq] at h
    intro p hp
    rw [List.mem_cons] at hp
    rcases hp with rfl | hMem
    . exact ⟨h.1.1, h.1.2⟩
    . exact ih h.2 p hMem

private theorem sizeOf_mem_list {α : Type} [SizeOf α] (xs : List α) (x : α) (hx : x ∈ xs) :
    sizeOf x < sizeOf xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.mem_cons] at hx
    rcases hx with rfl | hMem
    . simp only [List.cons.sizeOf_spec]; omega
    . have := ih hMem; simp only [List.cons.sizeOf_spec]; omega

private theorem sizeOf_mem_obj (kvs : List (String × JsonVal)) (p : String × JsonVal) (hp : p ∈ kvs) :
    sizeOf p.2 < sizeOf kvs := by
  have h1 := sizeOf_mem_list kvs p hp
  cases p
  simp only [Prod.mk.sizeOf_spec] at h1
  dsimp only
  omega

private theorem parseVal_digit_head (b : JsonBounds) (depth fuel' : Nat)
    (c : Char) (tail : List Char) (d : Nat) (hd : digitVal c = some d) :
    parseVal b depth (fuel' + 1) (c :: tail) =
      match parseNatDigits (c :: tail) 0 0 with
      | .error e => .error e
      | .ok (n, rem) => .ok (.jnat n, rem) := by
  have hcases :
      c = '0' ∨ c = '1' ∨ c = '2' ∨ c = '3' ∨ c = '4' ∨
      c = '5' ∨ c = '6' ∨ c = '7' ∨ c = '8' ∨ c = '9' := by
    unfold digitVal at hd
    split at hd <;> simp_all
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

private theorem parseVal_printJsonChars_aux (b : JsonBounds) :
    ∀ (sz : Nat) (v : JsonVal), sizeOf v <= sz →
    ∀ (depth fuel : Nat) (rest : List Char),
      jsonWellFormed b depth v = true →
      fuel >= (printJsonChars v).length + 1 →
      noLeadingDigit rest →
      parseVal b depth fuel (printJsonChars v ++ rest) = .ok (v, rest)
  | 0, v, hSz, _, _, _, _, _, _ => by
    have : sizeOf v >= 1 := by cases v <;> simp
    omega
  | sz + 1, v, hSz, depth, fuel, rest, hWf, hFuel, hRest => by
    cases fuel with
    | zero => simp at hFuel
    | succ fuel' =>
      cases v with
      | jnull =>
        simp [printJsonChars, parseVal, skipWs, isWs]
      | jbool bv =>
        cases bv <;> simp [printJsonChars, parseVal, skipWs, isWs]
      | jnat n =>
        have ⟨hDig, hLen, _⟩ := natToDigitsCore_props n
        cases hList : natToDigitsCore n with
        | nil => simp [hList] at hLen
        | cons c cs =>
          rw [hList] at hDig
          simp only [allDigits, List.all_cons, Bool.and_eq_true] at hDig
          cases hd : digitVal c with
          | none => simp [hd] at hDig
          | some d =>
            have hParse := parseNatDigits_natToDigitsCore n rest hRest
            rw [hList] at hParse
            simp only [printJsonChars, hList, List.cons_append]
            rw [parseVal_digit_head b depth fuel' c (cs ++ rest) d hd]
            simp only [List.cons_append] at hParse
            rw [hParse]
      | jstr s =>
        simp only [jsonWellFormed, decide_eq_true_eq] at hWf
        simp only [printJsonChars, escapeJsonStringChars, List.cons_append, List.append_assoc,
          List.nil_append, parseVal, skipWs_quote]
        have hStr := parseStringChars_escapeChars b.maxStringLen s.toList
          ((escapeChars s.toList ++ '"' :: rest).length + 1) rest [] 0 (by simp) (by omega)
        simp only [List.reverse_nil, List.nil_append, String.ofList_toList] at hStr
        rw [hStr]
      | jarr xs =>
        simp only [jsonWellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWf
        have hDepthPos : depth > 0 := hWf.1.1
        have hDepthNe0 : (depth == 0) = false := by simp; omega
        cases xs with
        | nil =>
          simp [printJsonChars, printListChars, parseVal, skipWs_lbrack, skipWs_rbrack, hDepthNe0]
        | cons x tail =>
          have hAllWf := jsonListWellFormed_mem b (depth - 1) (x :: tail) hWf.2
          rcases printJsonChars_head_props x with ⟨cx, csx, hHeadX, hNotWsX, hNeBrX, _⟩
          have hSkipHead : skipWs (printListChars (x :: tail) ++ ']' :: rest) =
              printListChars (x :: tail) ++ ']' :: rest := by
            cases tail with
            | nil =>
              simp only [printListChars, hHeadX, List.cons_append, skipWs, hNotWsX,
                Bool.false_eq_true, ↓reduceIte]
            | cons y ys =>
              simp only [printListChars, hHeadX, List.cons_append, List.append_assoc, skipWs,
                hNotWsX, Bool.false_eq_true, ↓reduceIte]
          have hNotClose : ∀ after, printListChars (x :: tail) ++ ']' :: rest ≠ ']' :: after := by
            intro after hEq
            cases tail with
            | nil =>
              simp only [printListChars, hHeadX, List.cons_append] at hEq
              cases hEq; exact hNeBrX rfl
            | cons y ys =>
              simp only [printListChars, hHeadX, List.cons_append, List.append_assoc] at hEq
              cases hEq; exact hNeBrX rfl
          simp only [printJsonChars, List.cons_append, List.append_assoc, List.nil_append,
            parseVal, skipWs_lbrack, hDepthNe0, Bool.false_eq_true, ↓reduceIte]
          rw [hSkipHead]
          split
          . rename_i after hEq; exact absurd hEq (hNotClose after)
          . have hFuelArr : fuel' >= (x :: tail).length := by
              simp only [printJsonChars, List.length_cons, List.length_append] at hFuel
              have hLenGe := printListChars_len_ge (x :: tail)
              omega
            have hStep : ∀ z ∈ x :: tail, ∀ t, noLeadingDigit t →
                parseVal b (depth - 1) fuel' (printJsonChars z ++ t) = .ok (z, t) := by
              intro z hz t ht
              have hSzZ : sizeOf z <= sz := by
                have := sizeOf_mem_list (x :: tail) z hz
                simp only [JsonVal.jarr.sizeOf_spec] at hSz; omega
              have hFz : fuel' >= (printJsonChars z).length + 1 := by
                simp only [printJsonChars, List.length_cons, List.length_append] at hFuel
                have hLe := printListChars_elem_lt (x :: tail) z hz
                omega
              exact parseVal_printJsonChars_aux b sz z hSzZ (depth - 1) fuel' t (hAllWf z hz) hFz ht
            have hArr := parseArrWith_printListChars b.maxElements
              (parseVal b (depth - 1) fuel') (x :: tail) (by simp) fuel' 0 [] rest
              hFuelArr (by omega) hStep
            simpa using hArr
      | jobj kvs =>
        simp only [jsonWellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWf
        have hDepthPos : depth > 0 := hWf.1.1.1
        have hDepthNe0 : (depth == 0) = false := by simp; omega
        cases kvs with
        | nil =>
          simp [printJsonChars, printObjChars, parseVal, skipWs_lbrace, skipWs_rbrace, hDepthNe0]
        | cons p tail =>
          rcases p with ⟨k, val⟩
          have hAllWf := jsonObjWellFormed_mem b (depth - 1) ((k, val) :: tail) hWf.2
          have hSkipHead : skipWs (printObjChars ((k, val) :: tail) ++ '}' :: rest) =
              printObjChars ((k, val) :: tail) ++ '}' :: rest := by
            cases tail <;>
              simp only [printObjChars, escapeJsonStringChars, List.cons_append, List.append_assoc,
                List.nil_append, skipWs_quote]
          have hNotClose : ∀ after, printObjChars ((k, val) :: tail) ++ '}' :: rest ≠ '}' :: after := by
            intro after hEq
            cases tail <;>
              (simp [printObjChars, escapeJsonStringChars, List.cons_append] at hEq)
          simp only [printJsonChars, List.cons_append, List.append_assoc, List.nil_append,
            parseVal, skipWs_lbrace, hDepthNe0, Bool.false_eq_true, ↓reduceIte]
          rw [hSkipHead]
          split
          . rename_i after hEq; exact absurd hEq (hNotClose after)
          . have hFuelObj : fuel' >= ((k, val) :: tail).length := by
              simp only [printJsonChars, List.length_cons, List.length_append] at hFuel
              have hLenGe := printObjChars_len_ge ((k, val) :: tail)
              omega
            have hStep : ∀ q ∈ (k, val) :: tail, ∀ t, noLeadingDigit t →
                parseVal b (depth - 1) fuel' (printJsonChars q.2 ++ t) = .ok (q.2, t) := by
              intro q hq t ht
              have hSzQ : sizeOf q.2 <= sz := by
                have := sizeOf_mem_obj ((k, val) :: tail) q hq
                simp only [JsonVal.jobj.sizeOf_spec] at hSz; omega
              have hFq : fuel' >= (printJsonChars q.2).length + 1 := by
                simp only [printJsonChars, List.length_cons, List.length_append] at hFuel
                rcases q with ⟨qk, qv⟩
                have hLe := printObjChars_val_lt ((k, val) :: tail) qk qv hq
                dsimp only; omega
              exact parseVal_printJsonChars_aux b sz q.2 hSzQ (depth - 1) fuel' t (hAllWf q hq).2 hFq ht
            have hObj := parseObjWith_printObjChars b.maxStringLen b.maxElements
              (parseVal b (depth - 1) fuel') ((k, val) :: tail) (by simp) fuel' 0 [] rest
              hFuelObj (by omega) hWf.1.2 (fun _ _ => rfl) (fun q hq => (hAllWf q hq).1) hStep
            simpa using hObj

theorem parseVal_printJsonChars (b : JsonBounds) (v : JsonVal)
    (depth fuel : Nat) (rest : List Char)
    (hWf : jsonWellFormed b depth v = true)
    (hFuel : fuel >= (printJsonChars v).length + 1)
    (hRest : noLeadingDigit rest) :
    parseVal b depth fuel (printJsonChars v ++ rest) = .ok (v, rest) :=
  parseVal_printJsonChars_aux b (sizeOf v) v (Nat.le_refl _) depth fuel rest hWf hFuel hRest

theorem parseJson_printJson (b : JsonBounds) (v : JsonVal)
    (hBytes : (printJson v).utf8ByteSize <= b.maxBytes)
    (hWf : jsonWellFormed b b.maxDepth v = true) :
    parseJson b (printJson v) = .ok v := by
  unfold parseJson
  have hNotGt : ¬((printJson v).utf8ByteSize > b.maxBytes) := by omega
  simp only [hNotGt, ↓reduceIte]
  have hToList : (printJson v).toList = printJsonChars v := by
    simp [printJson, String.toList_ofList]
  rw [hToList]
  have hVal := parseVal_printJsonChars b v b.maxDepth ((printJsonChars v).length + 2) [] hWf (by omega) trivial
  simp only [List.append_nil] at hVal
  rw [hVal]
  rfl

end CampCite.Export.Proofs
