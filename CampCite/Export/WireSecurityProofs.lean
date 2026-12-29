import CampCite.Export.WireCodec

namespace CampCite.Export.Proofs

open CampCite.Core
open CampCite.CTR13
open CampCite.Export

-- Bounded parser & security rejection theorems

theorem parseJson_rejects_oversized (b : JsonBounds) (s : String)
    (hBig : s.utf8ByteSize > b.maxBytes) :
    parseJson b s = .error .inputTooLarge := by
  unfold parseJson
  simp [hBig]

theorem parseJson_rejects_depth_zero_obj (b : JsonBounds)
    (hDepth : b.maxDepth = 0) (hBytes : b.maxBytes ≥ 2) :
    parseJson b "{}" = .error .depthExceeded := by
  unfold parseJson
  have hNotGt : ¬("{}".utf8ByteSize > b.maxBytes) := by
    have : "{}".utf8ByteSize = 2 := rfl
    omega
  have hSkip : skipWs ['{', '}'] = ['{', '}'] := rfl
  simp [hNotGt, hDepth, parseVal, hSkip]

theorem parseJson_rejects_duplicate_key :
    parseJson defaultBounds "{\"a\":1,\"a\":2}" = .error (.duplicateKey "a") := rfl

theorem decodeDocumentJson_rejects_bidi_escape :
    decodeDocumentJson defaultBounds
      "{\"records\":[{\"id\":\"r\\u202e1\",\"section\":\"G1.1\"}]}" =
      .error (.invalidCleanText "id") := rfl

theorem decodeDocumentJson_rejects_nul_escape :
    decodeDocumentJson defaultBounds
      "{\"records\":[{\"id\":\"r\\u00001\",\"section\":\"G1.1\"}]}" =
      .error (.invalidCleanText "id") := rfl

theorem decodeDocumentJson_rejects_trailing_dot_url :
    decodeDocumentJson defaultBounds
      "{\"records\":[{\"id\":\"r1\",\"section\":\"G1.1\",\"url\":\"https://example.org/book.\"}]}" =
      .error (.invalidUrl "url") := rfl

theorem decodeDocumentJson_rejects_unknown_field :
    decodeDocumentJson defaultBounds "{\"records\":[],\"bogus\":1}" =
      .error (.unknownField "bogus") := rfl

theorem decodeDocumentJson_rejects_string_too_long :
    parseJson { defaultBounds with maxStringLen := 3 } "\"abcd\"" =
      .error .stringTooLong := rfl

theorem decodeDocumentJson_rejects_collection_too_large :
    parseJson { defaultBounds with maxElements := 2 } "[1,2,3]" =
      .error .collectionTooLarge := rfl

theorem parseJson_rejects_leading_zero :
    parseJson defaultBounds "{\"schemaVersion\":01,\"records\":[]}" =
      .error (.invalidSyntax "leading zeros are not allowed in JSON numbers") := rfl

theorem parseJson_rejects_oversized_int :
    parseJson defaultBounds "1000000000000000000" =
      .error (.invalidSyntax "integer out of supported range") := rfl

theorem parseJson_decodes_surrogate_pair :
    parseJson defaultBounds "\"\\ud83d\\ude00\"" = .ok (.jstr "😀") := rfl

theorem parseJson_rejects_lone_surrogate :
    parseJson defaultBounds "\"\\ud800\"" =
      .error (.invalidEscape "lone surrogate code point") := rfl

theorem decodeDocumentJson_rejects_bare_scheme_url :
    decodeDocumentJson defaultBounds
      "{\"records\":[{\"id\":\"r1\",\"section\":\"G1.1\",\"url\":\"https://\"}]}" =
      .error (.invalidUrl "url") := rfl

theorem decodeDocumentJson_rejects_non_doi_url :
    decodeDocumentJson defaultBounds
      "{\"records\":[{\"id\":\"r1\",\"section\":\"G2.1\",\"doi\":\"https://example.org/item/1\"}]}" =
      .error (.invalidUrl "doi") := rfl

theorem decodeDocumentJson_rejects_userinfo_url :
    decodeDocumentJson defaultBounds
      "{\"records\":[{\"id\":\"r1\",\"section\":\"G24.1\",\"url\":\"https://user@example.org/p\"}]}" =
      .error (.invalidUrl "url") := rfl

theorem decodeDocumentJson_rejects_bad_port_url :
    decodeDocumentJson defaultBounds
      "{\"records\":[{\"id\":\"r1\",\"section\":\"G24.1\",\"url\":\"https://example.org:abc/p\"}]}" =
      .error (.invalidUrl "url") := rfl

theorem decodeDocumentJson_rejects_zwsp_clean_text :
    decodeDocumentJson defaultBounds
      "{\"records\":[{\"id\":\"r1\",\"section\":\"G1.1\",\"publisher\":\"Fjord\\u200bPress\"}]}" =
      .error (.invalidCleanText "publisher") := rfl

theorem escapeJsonString_escapes_bidi_rlo :
    escapeJsonString "k\u202ev" = "\"k\\u202ev\"" := rfl

theorem encodeWireErrorJson_strips_bidi_rlo :
    encodeWireErrorJson (.unknownField "k\u202ev") =
      "{\"error\":\"UNKNOWN_FIELD\",\"message\":\"Unknown JSON field: kv\"}" := rfl

theorem encodeWireErrorJson_strips_controls_and_newline :
    encodeWireErrorJson (.unknownField "bad\u001b[31m\u009b32m\u202e\nkey") =
      "{\"error\":\"UNKNOWN_FIELD\",\"message\":\"Unknown JSON field: bad[31m32mkey\"}" := rfl

end CampCite.Export.Proofs
