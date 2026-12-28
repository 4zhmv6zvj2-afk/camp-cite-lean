import CampCite.Core.CleanText

namespace CampCite.Export

inductive WireError where
  | inputTooLarge
  | outputTooLarge
  | depthExceeded
  | stringTooLong
  | collectionTooLarge
  | duplicateKey (key : String)
  | unknownField (field : String)
  | missingField (field : String)
  | invalidSyntax (detail : String)
  | invalidEscape (detail : String)
  | invalidCleanText (field : String)
  | invalidUrl (field : String)
  | invalidValue (field : String) (detail : String)
  deriving DecidableEq, Repr

structure JsonBounds where
  maxBytes : Nat := 1048576
  maxDepth : Nat := 32
  maxStringLen : Nat := 16384
  maxElements : Nat := 1024
  deriving DecidableEq, Repr

def defaultBounds : JsonBounds := {}

inductive JsonVal where
  | jnull
  | jbool (b : Bool)
  | jnat (n : Nat)
  | jstr (s : String)
  | jarr (xs : List JsonVal)
  | jobj (kvs : List (String × JsonVal))

private def jsonValEq : JsonVal → JsonVal → Bool
  | .jnull, .jnull => true
  | .jbool a, .jbool b => a == b
  | .jnat a, .jnat b => a == b
  | .jstr a, .jstr b => a == b
  | .jarr xs, .jarr ys => jsonListEq xs ys
  | .jobj xs, .jobj ys => jsonObjEq xs ys
  | _, _ => false
where
  jsonListEq : List JsonVal → List JsonVal → Bool
    | [], [] => true
    | x :: xs, y :: ys => jsonValEq x y && jsonListEq xs ys
    | _, _ => false
  jsonObjEq : List (String × JsonVal) → List (String × JsonVal) → Bool
    | [], [] => true
    | (k1, v1) :: xs, (k2, v2) :: ys => k1 == k2 && jsonValEq v1 v2 && jsonObjEq xs ys
    | _, _ => false

instance : BEq JsonVal := ⟨jsonValEq⟩

def hexDigit (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

def decDigit (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

def natToDigitsCore (n : Nat) : List Char :=
  if _h : n < 10 then [decDigit n]
  else natToDigitsCore (n / 10) ++ [decDigit (n % 10)]
termination_by n

def unicodeEscape4 (n : Nat) : List Char :=
  ['\\', 'u', hexDigit (n / 4096), hexDigit ((n / 256) % 16),
   hexDigit ((n / 16) % 16), hexDigit (n % 16)]

def escapeCharChars (c : Char) : List Char :=
  match c with
  | '"' => ['\\', '"']
  | '\\' => ['\\', '\\']
  | '\n' => ['\\', 'n']
  | '\r' => ['\\', 'r']
  | '\t' => ['\\', 't']
  | _ =>
    let n := c.toNat
    if n < 0x20 || CampCite.Core.isForbiddenControl c then
      if n <= 0xFFFF then
        unicodeEscape4 n
      else
        let u := n - 0x10000
        let hi := 0xD800 + u / 0x400
        let lo := 0xDC00 + u % 0x400
        unicodeEscape4 hi ++ unicodeEscape4 lo
    else
      [c]

def revPrepend : List Char → List Char → List Char
  | [], acc => acc
  | x :: xs, acc => revPrepend xs (x :: acc)

def escapeCharsAux (acc : List Char) : List Char → List Char
  | [] => acc.reverse
  | c :: cs => escapeCharsAux (revPrepend (escapeCharChars c) acc) cs

def escapeChars (cs : List Char) : List Char :=
  escapeCharsAux [] cs

def escapeJsonStringChars (s : String) : List Char :=
  '"' :: escapeChars s.toList ++ ['"']

def escapeJsonString (s : String) : String :=
  String.ofList (escapeJsonStringChars s)

mutual
  def printJsonChars : JsonVal → List Char
    | .jnull => ['n', 'u', 'l', 'l']
    | .jbool true => ['t', 'r', 'u', 'e']
    | .jbool false => ['f', 'a', 'l', 's', 'e']
    | .jnat n => natToDigitsCore n
    | .jstr s => escapeJsonStringChars s
    | .jarr xs => '[' :: printListChars xs ++ [']']
    | .jobj kvs => '{' :: printObjChars kvs ++ ['}']

  def printListChars : List JsonVal → List Char
    | [] => []
    | [x] => printJsonChars x
    | x :: y :: rest => printJsonChars x ++ ',' :: printListChars (y :: rest)

  def printObjChars : List (String × JsonVal) → List Char
    | [] => []
    | [(k, v)] => escapeJsonStringChars k ++ ':' :: printJsonChars v
    | (k, v) :: p :: rest =>
      escapeJsonStringChars k ++ ':' :: printJsonChars v ++ ',' :: printObjChars (p :: rest)
end

def printJson (v : JsonVal) : String :=
  String.ofList (printJsonChars v)

instance : Repr JsonVal :=
  ⟨fun v _ => Std.Format.text (printJson v)⟩

def isWs (c : Char) : Bool :=
  c == ' ' || c == '\n' || c == '\r' || c == '\t'

def skipWs : List Char → List Char
  | c :: cs => if isWs c then skipWs cs else c :: cs
  | [] => []

def hexVal (c : Char) : Option Nat :=
  match c with
  | '0' => some 0 | '1' => some 1 | '2' => some 2 | '3' => some 3 | '4' => some 4
  | '5' => some 5 | '6' => some 6 | '7' => some 7 | '8' => some 8 | '9' => some 9
  | 'a' | 'A' => some 10 | 'b' | 'B' => some 11 | 'c' | 'C' => some 12
  | 'd' | 'D' => some 13 | 'e' | 'E' => some 14 | 'f' | 'F' => some 15
  | _ => none

def digitVal (c : Char) : Option Nat :=
  match c with
  | '0' => some 0 | '1' => some 1 | '2' => some 2 | '3' => some 3 | '4' => some 4
  | '5' => some 5 | '6' => some 6 | '7' => some 7 | '8' => some 8 | '9' => some 9
  | _ => none

def parseUnicodeEscape (rest : List Char) : Except WireError (Char × List Char) :=
  match rest with
  | h1 :: h2 :: h3 :: h4 :: after =>
    match hexVal h1, hexVal h2, hexVal h3, hexVal h4 with
    | some d1, some d2, some d3, some d4 =>
      let cp := d1 * 4096 + d2 * 256 + d3 * 16 + d4
      if 0xD800 <= cp && cp <= 0xDBFF then
        match after with
        | '\\' :: 'u' :: l1 :: l2 :: l3 :: l4 :: after2 =>
          match hexVal l1, hexVal l2, hexVal l3, hexVal l4 with
          | some e1, some e2, some e3, some e4 =>
            let lo := e1 * 4096 + e2 * 256 + e3 * 16 + e4
            if 0xDC00 <= lo && lo <= 0xDFFF then
              let combined := 0x10000 + (cp - 0xD800) * 0x400 + (lo - 0xDC00)
              .ok (Char.ofNat combined, after2)
            else
              .error (.invalidEscape "lone surrogate code point")
          | _, _, _, _ => .error (.invalidEscape "invalid hex digits in \\u escape")
        | _ => .error (.invalidEscape "lone surrogate code point")
      else if 0xDC00 <= cp && cp <= 0xDFFF then
        .error (.invalidEscape "lone surrogate code point")
      else
        .ok (Char.ofNat cp, after)
    | _, _, _, _ => .error (.invalidEscape "invalid hex digits in \\u escape")
  | _ => .error (.invalidEscape "truncated \\u escape")

def parseStringChars (maxLen : Nat) :
    Nat → List Char → List Char → Nat → Except WireError (String × List Char)
  | 0, _, _, _ => .error (.invalidSyntax "unterminated string")
  | fuel + 1, cs, acc, len =>
    match cs with
    | [] => .error (.invalidSyntax "unterminated string")
    | '"' :: rest => .ok (String.ofList acc.reverse, rest)
    | '\\' :: esc :: rest =>
      if len >= maxLen then .error .stringTooLong
      else
        match esc with
        | '"' => parseStringChars maxLen fuel rest ('"' :: acc) (len + 1)
        | '\\' => parseStringChars maxLen fuel rest ('\\' :: acc) (len + 1)
        | '/' => parseStringChars maxLen fuel rest ('/' :: acc) (len + 1)
        | 'b' => parseStringChars maxLen fuel rest (Char.ofNat 0x08 :: acc) (len + 1)
        | 'f' => parseStringChars maxLen fuel rest (Char.ofNat 0x0C :: acc) (len + 1)
        | 'n' => parseStringChars maxLen fuel rest ('\n' :: acc) (len + 1)
        | 'r' => parseStringChars maxLen fuel rest ('\r' :: acc) (len + 1)
        | 't' => parseStringChars maxLen fuel rest ('\t' :: acc) (len + 1)
        | 'u' =>
          match parseUnicodeEscape rest with
          | .ok (ch, after) => parseStringChars maxLen fuel after (ch :: acc) (len + 1)
          | .error e => .error e
        | _ => .error (.invalidEscape "unsupported escape sequence")
    | '\\' :: [] => .error (.invalidEscape "trailing backslash")
    | c :: rest =>
      if c.toNat < 0x20 then
        .error (.invalidSyntax "unescaped control character in string")
      else if len >= maxLen then
        .error .stringTooLong
      else
        parseStringChars maxLen fuel rest (c :: acc) (len + 1)

def maxIntDigits : Nat := 18

def parseNatDigits : List Char → Nat → Nat → Except WireError (Nat × List Char)
  | c :: cs, acc, count =>
    match digitVal c with
    | some d =>
      if count >= maxIntDigits then
        .error (.invalidSyntax "integer out of supported range")
      else
        parseNatDigits cs (acc * 10 + d) (count + 1)
    | none =>
      if count == 0 then .error (.invalidSyntax "expected digit")
      else .ok (acc, c :: cs)
  | [], acc, count =>
    if count == 0 then .error (.invalidSyntax "expected digit")
    else .ok (acc, [])

def parseNat (cs : List Char) : Except WireError (Nat × List Char) :=
  match cs with
  | '0' :: c :: rest =>
    match digitVal c with
    | some _ => .error (.invalidSyntax "leading zeros are not allowed in JSON numbers")
    | none => .ok (0, c :: rest)
  | '0' :: [] => .ok (0, [])
  | _ => parseNatDigits cs 0 0

def hasKey (k : String) (kvs : List (String × JsonVal)) : Bool :=
  kvs.any (fun p => p.1 == k)

def noDupKeys : List (String × JsonVal) → Bool
  | [] => true
  | (k, _) :: rest => !hasKey k rest && noDupKeys rest

mutual
  def jsonWellFormed (b : JsonBounds) (depth : Nat) : JsonVal → Bool
    | .jnull => true
    | .jbool _ => true
    | .jnat n => (natToDigitsCore n).length <= maxIntDigits
    | .jstr s => s.toList.length <= b.maxStringLen
    | .jarr xs =>
      depth > 0 && xs.length <= b.maxElements && jsonListWellFormed b (depth - 1) xs
    | .jobj kvs =>
      depth > 0 && kvs.length <= b.maxElements && noDupKeys kvs &&
      jsonObjWellFormed b (depth - 1) kvs

  def jsonListWellFormed (b : JsonBounds) (d : Nat) : List JsonVal → Bool
    | [] => true
    | x :: xs => jsonWellFormed b d x && jsonListWellFormed b d xs

  def jsonObjWellFormed (b : JsonBounds) (d : Nat) : List (String × JsonVal) → Bool
    | [] => true
    | (k, v) :: rest =>
      k.toList.length <= b.maxStringLen && jsonWellFormed b d v && jsonObjWellFormed b d rest
end

def parseArrWith (maxElems : Nat)
    (step : List Char → Except WireError (JsonVal × List Char)) :
    Nat → List Char → List JsonVal → Nat → Except WireError (JsonVal × List Char)
  | 0, _, _, _ => .error (.invalidSyntax "parser fuel exhausted")
  | fuel' + 1, cs, acc, count =>
    if count >= maxElems then .error .collectionTooLarge
    else
      match step cs with
      | .error e => .error e
      | .ok (v, rem) =>
        match skipWs rem with
        | ',' :: more => parseArrWith maxElems step fuel' more (v :: acc) (count + 1)
        | ']' :: after => .ok (.jarr (v :: acc).reverse, after)
        | _ => .error (.invalidSyntax "expected ',' or ']' in array")

def parseObjWith (maxStrLen maxElems : Nat)
    (step : List Char → Except WireError (JsonVal × List Char)) :
    Nat → List Char → List (String × JsonVal) → Nat → Except WireError (JsonVal × List Char)
  | 0, _, _, _ => .error (.invalidSyntax "parser fuel exhausted")
  | fuel' + 1, cs, acc, count =>
    if count >= maxElems then .error .collectionTooLarge
    else
      match skipWs cs with
      | '"' :: rest =>
        match parseStringChars maxStrLen (maxStrLen + 1) rest [] 0 with
        | .error e => .error e
        | .ok (k, rem1) =>
          if hasKey k acc then
            .error (.duplicateKey k)
          else
            match skipWs rem1 with
            | ':' :: rem2 =>
              match step rem2 with
              | .error e => .error e
              | .ok (v, rem3) =>
                match skipWs rem3 with
                | ',' :: more => parseObjWith maxStrLen maxElems step fuel' more ((k, v) :: acc) (count + 1)
                | '}' :: after => .ok (.jobj ((k, v) :: acc).reverse, after)
                | _ => .error (.invalidSyntax "expected ',' or '}' in object")
            | _ => .error (.invalidSyntax "expected ':' after object key")
      | _ => .error (.invalidSyntax "expected string key in object")

def parseVal (b : JsonBounds) (depth : Nat) :
    Nat → List Char → Except WireError (JsonVal × List Char)
  | 0, _ => .error (.invalidSyntax "parser fuel exhausted")
  | fuel' + 1, cs =>
    let cs := skipWs cs
    match cs with
    | [] => .error (.invalidSyntax "unexpected end of input")
    | 'n' :: 'u' :: 'l' :: 'l' :: rest => .ok (.jnull, rest)
    | 't' :: 'r' :: 'u' :: 'e' :: rest => .ok (.jbool true, rest)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => .ok (.jbool false, rest)
    | '"' :: rest =>
      match parseStringChars b.maxStringLen (b.maxStringLen + 1) rest [] 0 with
      | .error e => .error e
      | .ok (s, rem) => .ok (.jstr s, rem)
    | '[' :: rest =>
      if depth == 0 then .error .depthExceeded
      else
        match skipWs rest with
        | ']' :: after => .ok (.jarr [], after)
        | other =>
          parseArrWith b.maxElements (parseVal b (depth - 1) fuel') fuel' other [] 0
    | '{' :: rest =>
      if depth == 0 then .error .depthExceeded
      else
        match skipWs rest with
        | '}' :: after => .ok (.jobj [], after)
        | other =>
          parseObjWith b.maxStringLen b.maxElements (parseVal b (depth - 1) fuel') fuel' other [] 0
    | c :: _ =>
      match digitVal c with
      | some _ =>
        match parseNat cs with
        | .error e => .error e
        | .ok (n, rem) => .ok (.jnat n, rem)
      | none => .error (.invalidSyntax "unexpected token")

def parseJson (b : JsonBounds) (input : String) : Except WireError JsonVal :=
  if input.utf8ByteSize > b.maxBytes then
    .error .inputTooLarge
  else
    let chars := input.toList
    match parseVal b b.maxDepth (chars.length + 2) chars with
    | .error e => .error e
    | .ok (v, rem) =>
      if (skipWs rem).isEmpty then .ok v
      else .error (.invalidSyntax "trailing tokens after JSON root")

end CampCite.Export
