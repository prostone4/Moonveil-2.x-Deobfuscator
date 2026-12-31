-- By LeakD - leakd.fr
local function __roblox_model(fallback_new)
	local M = {}

	function M.easingValue(alpha, style, direction)
		local power = ({Quad = 2, Cubic = 3, Quart = 4, Quint = 5})[style]
		if (not power and style ~= "Sine") or (direction ~= "In" and direction ~= "Out" and direction ~= "InOut") then
			error("unsupported easing style or direction", 2)
		end
		alpha = math.clamp(alpha, 0, 1)
		if style == "Sine" then
			if direction == "In" then return 1 - math.cos(alpha * math.pi / 2) end
			if direction == "Out" then return math.sin(alpha * math.pi / 2) end
			return (1 - math.cos(alpha * math.pi)) / 2
		end
		if direction == "In" then return alpha ^ power end
		if direction == "Out" then return 1 - (1 - alpha) ^ power end
		if alpha < 0.5 then return (2 * alpha) ^ power / 2 end
		return 1 - (2 * (1 - alpha)) ^ power / 2
	end

	local Vector3 = {}
	Vector3.__index = function(v, k)
		if k == "Magnitude" then return math.sqrt(v.X * v.X + v.Y * v.Y + v.Z * v.Z) end
		if k == "Unit" then
			local m = math.sqrt(v.X * v.X + v.Y * v.Y + v.Z * v.Z)
			return Vector3.new(v.X / m, v.Y / m, v.Z / m)
		end
		return Vector3[k]
	end
	function Vector3.new(x, y, z)
		return setmetatable({X = x or 0, Y = y or 0, Z = z or 0}, Vector3)
	end
	Vector3.__add = function(a, b) return Vector3.new(a.X + b.X, a.Y + b.Y, a.Z + b.Z) end
	Vector3.__sub = function(a, b) return Vector3.new(a.X - b.X, a.Y - b.Y, a.Z - b.Z) end
	Vector3.__unm = function(a) return Vector3.new(-a.X, -a.Y, -a.Z) end
	Vector3.__mul = function(a, b)
		if type(a) == "number" then a, b = b, a end
		if type(b) == "number" then return Vector3.new(a.X * b, a.Y * b, a.Z * b) end
		return Vector3.new(a.X * b.X, a.Y * b.Y, a.Z * b.Z)
	end
	Vector3.__div = function(a, b)
		if type(b) == "number" then return Vector3.new(a.X / b, a.Y / b, a.Z / b) end
		return Vector3.new(a.X / b.X, a.Y / b.Y, a.Z / b.Z)
	end
	Vector3.__eq = function(a, b) return a.X == b.X and a.Y == b.Y and a.Z == b.Z end
	Vector3.__tostring = function(v) return v.X .. ", " .. v.Y .. ", " .. v.Z end
	Vector3.Dot = function(a, b) return a.X * b.X + a.Y * b.Y + a.Z * b.Z end
	Vector3.zero = Vector3.new(0, 0, 0)
	Vector3.one = Vector3.new(1, 1, 1)
	M.Vector3 = Vector3

	local Ray = {}
	Ray.__index = Ray
	function Ray.new(origin, direction)
		return setmetatable({Origin = origin, Direction = direction}, Ray)
	end
	function Ray:ClosestPoint(point)
		local o, d = self.Origin, self.Direction
		local t = d.Unit:Dot(point - o)
		if t < 0 then t = 0 end
		return o + d.Unit * t
	end
	function Ray:Distance(point)
		return (point - self:ClosestPoint(point)).Magnitude
	end
	M.Ray = Ray

	local CFrame = {}
	CFrame.__index = CFrame
	function CFrame.new(x, y, z)
		if type(x) == "table" then x, y, z = x.X, x.Y, x.Z end
		local p = Vector3.new(x, y, z)
		return setmetatable({Position = p, p = p, X = p.X, Y = p.Y, Z = p.Z}, CFrame)
	end
	CFrame.__add = function(c, v) return CFrame.new(c.Position + v) end
	CFrame.__tostring = function(c) return tostring(c.Position) end
	M.CFrame = CFrame

	M.UDim2 = {fromOffset = function(x, y)
		return {X = {Scale = 0, Offset = x}, Y = {Scale = 0, Offset = y}}
	end}
	M.Path2DControlPoint = {new = function(position)
		return {Position = position}
	end}

	M.RaycastParams = {new = function() return {FilterDescendantsInstances = {}} end}
	M.OverlapParams = {new = function() return {} end}

	local Object = {}
	local modelled = setmetatable({}, {__mode = "k"})
	local function children_of(o)
		local out = {}
		for _, c in ipairs(rawget(o, "__children")) do out[#out + 1] = c end
		return out
	end
	local function descendants_of(o)
		local out, stack = {}, children_of(o)
		while #stack > 0 do
			local c = table.remove(stack, 1)
			out[#out + 1] = c
			if modelled[c] then
				for _, d in ipairs(children_of(c)) do stack[#stack + 1] = d end
			end
		end
		return out
	end
	local function unparent(o)
		local props = rawget(o, "__props")
		local p = props.Parent
		if p ~= nil and modelled[p] then
			local list = rawget(p, "__children")
			for i, c in ipairs(list) do if rawequal(c, o) then table.remove(list, i) break end end
		end
		props.Parent = nil
	end
	local function in_list(list, x)
		for _, y in ipairs(list or {}) do if rawequal(x, y) then return true end end
		return false
	end
	local methods = {}
	methods.GetChildren = children_of
	methods.getChildren = children_of
	methods.children = children_of
	methods.GetDescendants = descendants_of
	methods.Destroy = function(o)
		unparent(o)
		for _, c in ipairs(children_of(o)) do if modelled[c] then methods.Destroy(c) end end
	end
	methods.Remove = methods.Destroy
	methods.ClearAllChildren = function(o)
		for _, c in ipairs(children_of(o)) do if modelled[c] then methods.Destroy(c) end end
	end
	methods.IsA = function(o, class) return rawget(o, "__props").ClassName == class end
	methods.FindFirstChild = function(o, name)
		for _, c in ipairs(children_of(o)) do if modelled[c] and c.Name == name then return c end end
		return nil
	end
	methods.GetService = function(o, name)
		local s = rawget(o, "__services") and rawget(o, "__services")[name]
		if not s then error(tostring(name) .. " is not a valid Service name", 2) end
		return s
	end
	methods.IsLoaded = function(o) return true end
	methods.IsRunning = function(o) return true end
	methods.WaitForChild = function(o, name)
		for _, c in ipairs(children_of(o)) do if modelled[c] and c.Name == name then return c end end
		return nil
	end
	methods.Raycast = function(o, origin, dir, params)
		local only = params and params.IncludeInstances
		local best, bestT = nil, math.huge
		for _, p in ipairs(descendants_of(o)) do
			local props = modelled[p] and rawget(p, "__props")
			local ok = props and props.CFrame ~= nil and props.Size ~= nil and props.ClassName ~= "WorldModel"
			if ok and only ~= nil then ok = in_list(only, p) end
			if ok then
				local c, h = props.CFrame.Position, props.Size * 0.5
				local tmin, tmax = 0, 1
				for _, ax in ipairs({"X", "Y", "Z"}) do
					local o_, d = origin[ax], dir[ax]
					local lo, hi = c[ax] - h[ax], c[ax] + h[ax]
					if d == 0 then
						if o_ < lo or o_ > hi then tmin = math.huge end
					else
						local t1, t2 = (lo - o_) / d, (hi - o_) / d
						if t1 > t2 then t1, t2 = t2, t1 end
						if t1 > tmin then tmin = t1 end
						if t2 < tmax then tmax = t2 end
					end
				end
				if tmin <= tmax and tmin < bestT then best, bestT = p, tmin end
			end
		end
		if best == nil then return nil end
		return {Instance = best, Position = origin + dir * bestT, Distance = (dir * bestT).Magnitude,
			Normal = Vector3.new(0, 0, 0), Material = "Plastic"}
	end
	methods.GetPartBoundsInBox = function(o, cf, size, params)
		if params and next(params) then error("unsupported overlap filter") end
		local result, center, half = {}, cf.Position, size * 0.5
		for _, part in ipairs(descendants_of(o)) do
			local p = modelled[part] and rawget(part, "__props")
			if p and p.ClassName == "Part" then
				local c, h = p.CFrame.Position, p.Size * 0.5
				if math.abs(c.X - center.X) <= h.X + half.X
						and math.abs(c.Y - center.Y) <= h.Y + half.Y
						and math.abs(c.Z - center.Z) <= h.Z + half.Z then
					result[#result + 1] = part
				end
			end
		end
		return result
	end
	methods.GetPartBoundsInRadius = function(o, center, radius, params)
		if params and next(params) then error("unsupported overlap filter") end
		local result = {}
		for _, part in ipairs(descendants_of(o)) do
			local p = modelled[part] and rawget(part, "__props")
			if p and p.ClassName == "Part" then
				local c, h = p.CFrame.Position, p.Size * 0.5
				local dx = math.max(0, math.abs(c.X - center.X) - h.X)
				local dy = math.max(0, math.abs(c.Y - center.Y) - h.Y)
				local dz = math.max(0, math.abs(c.Z - center.Z) - h.Z)
				if dx * dx + dy * dy + dz * dz <= radius * radius then result[#result + 1] = part end
			end
		end
		return result
	end
	methods.Spherecast = function(o, origin, radius, dir, params)
		local axis, delta
		for _, name in ipairs({"X", "Y", "Z"}) do
			if dir[name] ~= 0 then
				if axis then error("unsupported diagonal Spherecast") end
				axis, delta = name, dir[name]
			end
		end
		if not axis or radius <= 0 then error("unsupported Spherecast") end
		local sign = delta > 0 and 1 or -1
		local best, distance, face
		for _, part in ipairs(descendants_of(o)) do
			local p = modelled[part] and rawget(part, "__props")
			if p and p.ClassName == "Part" and (not params or params.IncludeInstances == nil
					or in_list(params.IncludeInstances, part)) then
				local center, half = p.CFrame.Position, p.Size * 0.5
				for _, name in ipairs({"X", "Y", "Z"}) do
					if name ~= axis and (origin[name] < center[name] - half[name]
							or origin[name] > center[name] + half[name]) then
						error("unsupported Spherecast near a box edge")
					end
				end
				local surface = center[axis] - sign * half[axis]
				local travel = (surface - sign * radius - origin[axis]) * sign
				if travel >= 0 and travel <= math.abs(delta) and (not distance or travel < distance) then
					best, distance, face = part, travel, surface
				end
			end
		end
		if not best then return nil end
		local xyz = {X = origin.X, Y = origin.Y, Z = origin.Z}
		local normal = {X = 0, Y = 0, Z = 0}
		xyz[axis], normal[axis] = face, -sign
		return {Instance = best, Position = Vector3.new(xyz.X, xyz.Y, xyz.Z), Distance = distance,
			Normal = Vector3.new(normal.X, normal.Y, normal.Z), Material = "Plastic"}
	end
	local ALIASES = {workspace = true, getService = true, service = true, findFirstChild = true,
		getChildren = true, children = true, isA = true, clone = true, destroy = true, remove = true,
		isDescendantOf = true, findFirstChildOfClass = true, connect = true, wait = true}
	M.ALIASES = ALIASES
	M.PROBES = {}
	Object.__index = function(o, k)
		local props = rawget(o, "__props")
		if k == "Position" and props.ClassName == "Part" then return props.CFrame.Position end
		if M.PROBES[k] then
			error(tostring(k) .. " is not a valid member of " .. props.ClassName .. " \"" .. tostring(props.Name) .. "\"", 2)
		end
		local v = props[k]
		if v ~= nil then return v end
		if methods[k] then return methods[k] end
		if ALIASES[k] then return function() return nil end end
		local s = rawget(o, "__services")
		if s and s[k] then return s[k] end
		if k == "Parent" then return nil end
		if type(k) == "string" and string.match(k, "^%u") then return nil end
		error(tostring(k) .. " is not a valid member of " .. props.ClassName .. " \"" .. tostring(props.Name) .. "\"", 2)
	end
	Object.__newindex = function(o, k, v)
		local props = rawget(o, "__props")
		if k == "Parent" then
			unparent(o)
			props.Parent = v
			if v ~= nil and modelled[v] then
				local l = rawget(v, "__children")
				l[#l + 1] = o
			end
			return
		end
		props[k] = v
	end
	Object.__call = function(o)
		error("attempt to call a Instance value", 2)
	end
	Object.__tostring = function(o) return tostring(rawget(o, "__props").Name) end
	local function new_object(class)
		local o = setmetatable({__props = {ClassName = class, Name = class}, __children = {}}, Object)
		modelled[o] = true
		return o
	end
	M.new_object = new_object
	M.is_modelled = function(o) return modelled[o] == true end
	local MODELLED = {WorldModel = true, Part = true, Model = true, Folder = true,
		ScreenGui = true, Frame = true, Path2D = true}
	M.Instance = {new = function(class, parent)
		if fallback_new ~= nil and not MODELLED[class] then return fallback_new(class, parent) end
		local o = new_object(class)
		if class == "Part" then
			local props = rawget(o, "__props")
			props.Size = Vector3.new(4, 1, 2)
			props.CFrame = CFrame.new(0, 0, 0)
			props.Anchored = false
			props.CanCollide = true
			props.GetClosestPointOnSurface = function(part, point)
				local p = rawget(part, "__props")
				local center, half = p.CFrame.Position, p.Size * 0.5
				return Vector3.new(
					math.clamp(point.X, center.X - half.X, center.X + half.X),
					math.clamp(point.Y, center.Y - half.Y, center.Y + half.Y),
					math.clamp(point.Z, center.Z - half.Z, center.Z + half.Z))
			end
		elseif class == "Frame" then
			rawget(o, "__props").AbsoluteSize = {X = 0, Y = 0}
		elseif class == "Path2D" then
			local props = rawget(o, "__props")
			props.SetControlPoints = function(path, points)
				rawget(path, "__props").__points = points
			end
			local function endpoints(path)
				local points = rawget(path, "__props").__points
				if not points or #points ~= 2 then error("unsupported Path2D control points") end
				local a, b = points[1].Position, points[2].Position
				if a.X.Scale ~= 0 or a.Y.Scale ~= 0 or b.X.Scale ~= 0 or b.Y.Scale ~= 0 then
					error("unsupported Path2D scaled coordinates")
				end
				return a, b
			end
			props.GetPositionOnCurve = function(path, t)
				if t ~= 0.5 then error("unsupported Path2D position parameter") end
				local a, b = endpoints(path)
				return M.UDim2.fromOffset((a.X.Offset + b.X.Offset) / 2, (a.Y.Offset + b.Y.Offset) / 2)
			end
			props.GetTangentOnCurve = function(path, t)
				if t ~= 0 then error("unsupported Path2D tangent parameter") end
				local a, b = endpoints(path)
				return {X = b.X.Offset - a.X.Offset, Y = b.Y.Offset - a.Y.Offset}
			end
		end
		if parent ~= nil then o.Parent = parent end
		return o
	end}

	M.LINE = 1
	M.traceback = function(msg, level)
		local head = msg ~= nil and (tostring(msg) .. "\n") or ""
		return head .. "Script:" .. M.LINE .. "\nScript:" .. M.LINE .. "\n"
	end
	M.info = function(a, b, c)
		local what, r
		if type(a) == "thread" then
			what = c
			r = table.pack(debug.info(a, b, c))
		elseif type(a) == "number" then
			what = b
			r = table.pack(debug.info(a + 1, b))
		else
			what = b
			r = table.pack(debug.info(a, b))
		end
		if type(what) == "string" then
			local i = 0
			for ch in string.gmatch(what, ".") do
				if ch ~= ">" then
					i = i + 1
					if ch == "l" and r[i] ~= nil then r[i] = M.LINE end
				end
			end
		end
		return table.unpack(r, 1, r.n)
	end
	return M
end
