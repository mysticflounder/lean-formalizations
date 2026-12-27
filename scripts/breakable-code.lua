-- Pandoc filter: allow line breaks inside inline code after "_", "." and "/",
-- and before a capital letter that follows a lower-case letter or digit.
local special = {
  ["\\"] = "\\textbackslash{}", ["{"] = "\\{", ["}"] = "\\}",
  ["$"] = "\\$", ["&"] = "\\&", ["#"] = "\\#", ["%"] = "\\%",
  ["_"] = "\\_\\allowbreak{}", ["."] = ".\\allowbreak{}",
  ["/"] = "/\\allowbreak{}", ["~"] = "\\textasciitilde{}",
  ["^"] = "\\textasciicircum{}",
}

function Code(el)
  if not FORMAT:match("latex") then return nil end
  local out = {}
  local prev = ""
  for _, cp in utf8.codes(el.text) do
    local ch = utf8.char(cp)
    if ch:match("^%u$") and prev:match("^[%l%d]$") then
      out[#out + 1] = "\\allowbreak{}"
    end
    out[#out + 1] = special[ch] or ch
    prev = ch
  end
  return pandoc.RawInline("latex", "\\texttt{" .. table.concat(out) .. "}")
end
