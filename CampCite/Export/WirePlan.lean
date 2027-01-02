import CampCite.Core
import CampCite.Export.Json
import CampCite.Export.WireCore

namespace CampCite.Export

open CampCite.Core
open CampCite.Export.WireCore

def encodeTextStyle : TextStyle → JsonVal
  | .plain => .jstr "plain"
  | .italic => .jstr "italic"
  | .bold => .jstr "bold"
  | .superscript => .jstr "superscript"
  | .smallCaps => .jstr "small_caps"

def encodeTextRun (r : TextRun) : JsonVal :=
  .jobj [("style", encodeTextStyle r.style), ("text", .jstr r.text.val)]

def encodeStyledText (st : StyledText) : JsonVal :=
  .jarr (st.map encodeTextRun)

def encodeSeverity : Severity → JsonVal
  | .error => .jstr "error"
  | .warning => .jstr "warning"
  | .info => .jstr "info"

def encodeDiagnostic (d : Diagnostic) : JsonVal :=
  .jobj (optFields [
    ("code", some (.jstr d.code.val)),
    ("severity", some (encodeSeverity d.severity)),
    ("recordId", d.recordId.map (fun t => .jstr t.val)),
    ("message", some (.jstr d.message.val))
  ])

def encodeVerdict : Verdict → JsonVal
  | .ready => .jstr "ready"
  | .needsInput => .jstr "needs_input"
  | .refused => .jstr "refused"

def encodeRenderedNote (n : RenderedNote) : JsonVal :=
  .jobj [
    ("number", .jnat n.number),
    ("clusterId", .jstr n.clusterId.val),
    ("runs", encodeStyledText n.content),
    ("plain", .jstr n.content.plainText)
  ]

def encodePlanFields (p : DocumentPlan) : List (String × JsonVal) :=
  let base : List (String × JsonVal) := [
    ("verdict", encodeVerdict p.verdict),
    ("renderedClusters", .jarr (p.renderedClusters.map fun c =>
      .jobj [("id", .jstr c.id.val), ("runs", encodeStyledText c.content), ("plain", .jstr c.content.plainText)])),
    ("bibliography", .jarr (p.bibliography.map fun e =>
      .jobj [("recordId", .jstr e.recordId.val), ("runs", encodeStyledText e.content), ("plain", .jstr e.content.plainText)])),
    ("diagnostics", .jarr (p.diagnostics.map encodeDiagnostic))
  ]
  if p.notes.isEmpty then base
  else base ++ [("notes", .jarr (p.notes.map encodeRenderedNote))]

def encodePlan (p : DocumentPlan) : JsonVal :=
  .jobj (encodePlanFields p)

end CampCite.Export
